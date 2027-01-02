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

Require Import Commands CommandProgram BlankOwner.
(* The caller supplies a seam in the old source, NOT an accepted grant.
   For arbitrary invalid or stale coordinates the command has no output.
   A legal empty row owns zero old units and the complete pair, even
   when the old and new visible text are both empty. *)
Definition placeBlock limit s point prefix suffix text label wave :=
 insertAt limit s point (prefix++encode text label wave++suffix).

(* The site is computed from a verified gap in the old document. A
   table's continuation consumes exactly one of its existing line feeds
   when present. No unit of either adjacent owner may be overwritten. *)
Require MarkupProgram.

Definition blankIntent frame left right n continuation label wave :=
 let wanted:=if frame:bool then 1 else left in
 let used:=Nat.min wanted n in
 let intro:=if frame then continuation++[LF]++[LF] else [] in
 let edge:=intendedEdge wave [] in
 (copies (wanted-used) LF++intro)++
 ((edge++FenceProgram.token label)++LF::LF::edge)++copies (right-(n-used)) LF.
