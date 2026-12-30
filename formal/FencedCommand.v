(* A body command has two independently computed outputs. The view
   receives the literal payload as code rows. The source receives the
   exact concatenations extracted from RawCode::FencedUnit::encode.
   No opener, closer, payload lines, width or parse are supplied. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
  FenceProgram FenceLexer Paste FenceWidth FenceWriter ContainerProgram
  ContainerScope ContainerRepairProgram ContainerRepair RowIntervals RetainedRows
  RawSource SourceRows.
Set Implicit Arguments.
Definition requestedWidth wave text := widthFor wave 0 (map rowText (physical text)).
Definition intendedEdge wave text := delimiter wave (requestedWidth wave text).
Definition intendedOpening wave text lang := intendedEdge wave text ++ FenceProgram.token lang.
Definition intendedRows wave text lang :=
 row (intendedOpening wave text lang) Opening::
 map (fun t=>row t Code) (physical text)++[row (intendedEdge wave text) Closing].
Lemma measured_width wave lines : forall current,
 measureWidth wave current lines = enclose wave current (map rowText lines).
Proof.
 induction lines as [|x xs IH];intro;[reflexivity|].
 cbn [measureWidth enclose map]. rewrite physical_read. apply IH.
Qed.
Theorem exact_wire text lang wave :
 encode text lang wave =
 intendedOpening wave text lang ++ LF :: (text ++ LF :: intendedEdge wave text).
Proof.
 unfold encode,intendedOpening,intendedEdge,requestedWidth,delimiter.
 rewrite measured_width,(native_minimum wave _ 0),<- !app_assoc. reflexivity.
Qed.
Lemma header_plain_units wave width lang :
 plain (delimiter wave width ++ FenceProgram.token lang)=true.
Proof.
 assert (L:forall s, safe s=true -> plain s=true).
 { induction s as [|x xs IH];[reflexivity|].
   cbn [plain safe]. destruct (reserved x) eqn:D;[discriminate|].
   destruct (Nat.eqb x LF) eqn:E;[apply eqb_true in E;subst;discriminate|exact IH]. }
 unfold delimiter. generalize (3+width). intro k.
 induction k;[apply L;exact (proj2 (any_language lang))|]. destruct wave;exact IHk.
Qed.
Lemma payload_safe wave text last :
 held [] (mark wave (requestedWidth wave text) last) (physical text)=true.
Proof.
 pose proof (arbitrary_code_paste wave 0 (map rowText (physical text))) as H.
 fold (requestedWidth wave text) in H.
 revert H. generalize (requestedWidth wave text). generalize (physical text).
 intros rows width. induction rows as [|x xs IH];[reflexivity|].
 cbn [map ahead held]. unfold genuineCloser. cbn [continued stay position complete spare pendingText].
 unfold closesLine. destruct (boundary (rowText x)) as [m|] eqn:M.
 - unfold EditRender.closes. cbn [tilde extra].
   destruct (andb (bare m) _) eqn:C;[discriminate|].
   destruct (deep x 0);exact IH.
 - destruct (deep x 0);exact IH.
Qed.
Lemma opener wave width lang :
 ContainerProgram.scan beginScope (delimiter wave width++FenceProgram.token lang)=
 view Open (pos (delimiter wave width++FenceProgram.token lang) 0 0)
       (context [] (Some (mark wave width (padding (FenceProgram.token lang)))) 0).
Proof.
 set (s:=delimiter wave width++FenceProgram.token lang).
 assert (D:descend (length s) (pos s 0 0)=([],pos s 0 0)) by (destruct wave;reflexivity).
 assert (T:ContainerProgram.token (pos s 0 0)=
    Some (mark wave width (padding (FenceProgram.token lang)))).
 { unfold ContainerProgram.token;cbn [pendingText spare].
   assert (V:deep s 0=false) by (destruct wave;reflexivity). rewrite V. apply emitted_header. }
 unfold ContainerProgram.scan. cbn [stay beginScope complete kept position openingIndent active parents].
 unfold freshScope. cbn [pendingText]. rewrite D,T. destruct wave;reflexivity.
Qed.
Lemma split_wire wave text lang :
 physical (encode text lang wave)=intendedOpening wave text lang::
     physical text++[intendedEdge wave text].
Proof.
 rewrite exact_wire,line_break by apply header_plain_units.
 f_equal. apply last_break. apply clean_marker.
Qed.
Theorem literal_reopens wave text lang :
 referenceRows beginScope (physical (encode text lang wave))=intendedRows wave text lang.
Proof.
 rewrite split_wire,<-(raw_roles horizontal).
 unfold intendedRows,intendedOpening,intendedEdge.
 refine (proj2 (@close_restores horizontal beginScope
   (delimiter wave (requestedWidth wave text)++FenceProgram.token lang)
   [] (mark wave (requestedWidth wave text) (padding (FenceProgram.token lang)))
   0 (physical text) (delimiter wave (requestedWidth wave text)) []
   ltac:(rewrite opener;reflexivity) ltac:(rewrite opener;reflexivity)
   (payload_safe wave text _) eq_refl _)).
 unfold genuineCloser,closesLine. cbn [continued stay position pendingText].
 rewrite <-physical_read,bare_read. unfold EditRender.closes.
 cbn [bare tilde extra]. rewrite leb_refl. destruct wave;reflexivity.
Qed.


(* Encoding is total over real strings including unpaired surrogates.
   No use of an implicit final paragraph and no line trimming. *)
Definition encodable t := units (asString t)=t.
Lemma joined_bytes x y : encodable x -> encodable y -> encodable (x++y).
Proof. unfold encodable. rewrite asString_app. now intros -> ->. Qed.
Lemma edge_bytes wave n : encodable (delimiter wave n).
Proof.
 unfold delimiter. generalize (3+n). induction n0;[reflexivity|].
 change (encodable ([symbol wave]++copies n0 (symbol wave))).
 apply joined_bytes;[destruct wave;reflexivity|assumption].
Qed.
Lemma language_bytes s : encodable (FenceProgram.token (units s)).
Proof.
 assert (Q:forall x,unit (decodeUnit x)=x -> encodable (quoteUnit x)).
 { intro x. do 127 (destruct x as [|x];[intros;reflexivity|]).
   intro H. apply (f_equal (fun k=>[k])) in H. exact H. }
 induction s as [|ch rest IH];[reflexivity|].
 change (encodable (quoteUnit (unit ch)++FenceProgram.token (units rest))).
 apply joined_bytes;[apply Q;now rewrite roundtrip_unit|exact IH].
Qed.
Definition blockString body lang wave := asString (encode (units body) (units lang) wave).
Lemma block_units body lang wave :
 units (blockString body lang wave)=encode (units body) (units lang) wave.
Proof.
 unfold blockString. fold (encodable (encode (units body) (units lang) wave)).
 rewrite exact_wire. unfold intendedOpening,intendedEdge.
 apply joined_bytes;[apply joined_bytes;[apply edge_bytes|apply language_bytes]|].
 change (encodable ([LF]++units body++[LF]++delimiter wave (requestedWidth wave (units body)))).
 apply joined_bytes;[reflexivity|]. apply joined_bytes;[unfold encodable;now rewrite exact_string|].
 apply joined_bytes;[reflexivity|apply edge_bytes].
Qed.

(* The explicit body command edits a payload, without interpreting new
   Markdown tokens as instructions. Endpoints may be reversed or invalid.
   The reference edits characters only. The native builder edits pieces. *)
Require Import DirectUpdate.
Definition beginDocument s := document (snapshot s initialAttention) [] [] EmptyString None.
Definition editPayload limit old commands :=
 source (EditRender.run (invoke limit) (beginDocument old) commands).
Definition expectPayload limit old commands :=
 source (EditRender.run (send limit) (beginDocument old) commands).
Lemma payload_exact limit old commands :
 editPayload limit old commands=expectPayload limit old commands.
Proof.
 unfold editPayload,expectPayload. generalize (beginDocument old).
 induction commands;intro;[reflexivity|]. cbn [EditRender.run].
 rewrite implemented_request. apply IHcommands.
Qed.
Theorem block_edit_contract limit (old lang:string) commands wave cuts :
 let body:=expectPayload limit old commands in
 let submitted:=blockString (editPayload limit old commands) lang wave in
 let disk:=readString (pieces cuts (units submitted)) in
 let edge:=intendedEdge wave (units body) in
 units submitted=(edge++FenceProgram.token (units lang))++LF::(units body++LF::edge) /\
 disk=submitted /\ fromString disk=intendedRows wave (units body) (units lang).
Proof.
 unfold readString. rewrite payload_exact,read_pieces,exact_string.
 cbn zeta. split;[rewrite block_units;apply exact_wire|]. split;[reflexivity|].
 unfold fromString. rewrite block_units. apply literal_reopens.
Qed.
Print Assumptions exact_wire.
Print Assumptions literal_reopens.
Print Assumptions block_edit_contract.


Require Import Commands CommandProgram BlankOwner.
(* The caller supplies a seam in the old source, NOT an accepted grant.
   For arbitrary invalid or stale coordinates the command has no output.
   A legal empty row owns zero old units and the complete pair, even
   when the old and new visible text are both empty. *)
Definition placeBlock limit s point prefix suffix text label wave :=
 insertAt limit s point (prefix++encode text label wave++suffix).
Theorem place_exact limit s point prefix suffix text label wave :
 placeBlock limit s point prefix suffix text label wave =
 expected limit s (Offset point) (Offset point)
  (prefix++(intendedOpening wave text label++LF::(text++LF::intendedEdge wave text))++suffix).
Proof. unfold placeBlock,insertAt. rewrite arbitrary_slice,exact_wire. reflexivity. Qed.
Theorem blank_is_a_change limit left right prefix suffix label wave :
 let s:=left++right in
 let value:=prefix++encode [] label wave++suffix in
 length s<=limit -> length (left++value++right)<=limit ->
 Native.seam s (length left)=true ->
 placeBlock limit s (length left) prefix suffix [] label wave=Some (left++value++right) /\
 splice (left++value++right) (length left) (length value) []=s /\
 referenceRows beginScope (physical (encode [] label wave))=
   row (intendedOpening wave [] label) Opening::
   row [] Code::[row (intendedEdge wave []) Closing].
Proof.
 intros s value A B C. split;[now apply insert_exact|].
 split;[now rewrite write_exact|apply literal_reopens].
Qed.
Print Assumptions place_exact.
Print Assumptions blank_is_a_change.

(* The site is computed from a verified gap in the old document. A
   table's continuation consumes exactly one of its existing line feeds
   when present. No unit of either adjacent owner may be overwritten. *)
Require MarkupProgram.
Lemma prefix_bounded frame left n :
 MarkupProgram.gapPrefix frame left n<=n.
Proof.
 unfold MarkupProgram.gapPrefix. destruct frame.
 - destruct n;[apply le_n|apply le_n_S,le_0_n].
 - destruct (Nat.leb left n) eqn:E;[now apply le_bool|apply le_n].
Qed.
Definition blankIntent frame left right n continuation label wave :=
 let wanted:=if frame:bool then 1 else left in
 let used:=Nat.min wanted n in
 let intro:=if frame then continuation++[LF]++[LF] else [] in
 let edge:=intendedEdge wave [] in
 (copies (wanted-used) LF++intro)++
 ((edge++FenceProgram.token label)++LF::LF::edge)++copies (right-(n-used)) LF.
Lemma prefix_exact frame left n :
 MarkupProgram.gapPrefix frame left n=Nat.min (if frame then 1 else left) n.
Proof.
 destruct frame;[now destruct n|].
 unfold MarkupProgram.gapPrefix.
 revert n. induction left;intros [|n];try reflexivity.
 cbn [Nat.min Nat.leb]. rewrite <-IHleft. destruct (Nat.leb left n);reflexivity.
Qed.
Theorem blank_wire_exact n l r frame continuation label wave :
 blankWire n l r frame continuation label wave=
 blankIntent frame l r n continuation label wave.
Proof.
 unfold blankWire,blankIntent. rewrite prefix_exact,exact_wire.
 unfold intendedOpening. now rewrite <-app_assoc.
Qed.
Theorem blank_site_call limit s low n l r frame continuation label wave :
 let point:=low+Nat.min (if frame:bool then 1 else l) n in
 let value:=blankIntent frame l r n continuation label wave in
 point<=low+n /\
 blankCall limit s low n l r frame continuation label wave=
 expected limit s (Offset point) (Offset point) value.
Proof.
 intros point value. unfold point,value,blankCall,insertAt.
 rewrite blank_wire_exact,<-prefix_exact. split.
 - apply Rank.plus_both;[apply le_n|apply prefix_bounded].
 - apply arbitrary_slice.
Qed.
Theorem blank_dispatch limit s low n l r frame continuation label wave :
 let p:=low+Nat.min (if frame:bool then 1 else l) n in
 let value:=blankIntent frame l r n continuation label wave in
 low+n<=length s -> length s<=limit -> length s+length value<=limit ->
 Native.seam s p=true ->
 let next:=firstn p s++value++skipn p s in
 blankAdmission true true true true false false false false true true=true /\
 blankCurrent true true true true true true=true /\
 blankCall limit s low n l r frame continuation label wave=Some next /\
 splice next p (length value) []=s.
Proof.
 intros p value E L A B next. split;[reflexivity|]. split;[reflexivity|].
 destruct (blank_site_call limit s low n l r frame continuation label wave) as [P I].
 fold p value in I,P. assert (H:p<=length s) by (eapply Rank.trans;eassumption).
 split.
 - rewrite I. unfold expected. rewrite leb_refl,(proj1 (le_bool _ _) H),
     (proj1 (le_bool _ _) L),B.
   assert (Z:p-p=0) by (clear;induction p;auto).
   rewrite Z. replace (length s-0) with (length s) by (destruct (length s);reflexivity).
   now rewrite (proj1 (le_bool _ _) A).
 - assert (K:length (firstn p s)=p).
   { clear -H. revert s H. induction p;intros [|x xs] H;try reflexivity;[inversion H|].
     cbn [firstn length]. f_equal. apply IHp. now apply le_S_n. }
   unfold next.
   replace (splice (firstn p s++value++skipn p s) p (length value) [])
     with (splice (firstn p s++value++skipn p s) (length (firstn p s)) (length value) [])
       by now rewrite K.
   rewrite write_exact. apply take_drop.
Qed.
Print Assumptions blank_dispatch.
