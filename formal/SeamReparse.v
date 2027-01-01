(* Rebuild owners from the new source. The private formula projection
   is not the Markdown token stream: code ticks and hidden attributes
   must retain their actual spelling in the latter. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender StringEditor Operations Rank Balance Restriction
 ScopeBoundaries InlineProgram InlineScope SourceMarkup SourceLex SourcePriority
 MarkdownGrammar MathProgram MathScope FormulaWriterProgram FormulaReceiptsProgram
 FormulaReceipts DelimiterCuts DelimiterTrace LocationLoop DelimiterCompetition.
Require CallbackProgram ReferenceSearch ReferenceSelection ReferenceRanges
 HtmlProgram HtmlOwnership FastPaths EscapeProgram EscapeEvents EscapeOwnership.
Set Implicit Arguments.

Definition tape read raw :=
 tagSource (captureInput (CallbackProgram.collect read) raw) 0 raw.
Definition names read raw :=
 environment (ReferenceSearch.declarations read raw) raw.
Definition markdown read raw:=tokens (names read raw) raw.

Lemma partition {A} n (s:list A) : firstn n s++skipn n s=s.
Proof.
 revert s. induction n;intros [|c t];try reflexivity. cbn. now rewrite IHn.
Qed.
Lemma rank_prefix {A} n (s:list A) :
 n<=length s -> length (firstn n s)=n.
Proof.
 revert s. induction n;intros [|c t] H;try reflexivity;[inversion H|].
 cbn [length firstn]. now rewrite IHn by now apply le_S_n.
Qed.
Definition window read raw i size := firstn size (skipn i (tape read raw)).
Definition measured read raw i size :=
 let w:=window read raw i size in issue (originalUnits w) (shielded w).

Theorem bounded_receipt read raw i size r :
 measured read raw i size=Some r ->
 i+width r<=length raw /\ width r<=size /\
 let pos:=object i (i+width r) in
 exists d tex rest,
  let spelling:=candidate d (displayed r) tex in
  complete pos raw (firstn i raw) spelling rest /\
  payload r=decodePayload (trim tex).
Proof.
 unfold measured,window. set (xs:=tape read raw). set (more:=skipn i xs).
 set (w:=firstn size more). intro H.
 destruct (receipt_owner w H) as [d [m [p [data [tail [saved [A [B [C [D [F E]]]]]]]]]]].
 subst r. set (field:=candidate d m data).
 assert (N:field<>[]) by (unfold field,candidate;now destruct d,m).
 assert (W:originalUnits w=field++saved) by exact B.
 assert (K:i<=length xs).
 { destruct (Nat.leb i (length xs)) eqn:L;[now apply le_bool|].
   assert (Z:forall (s:list UnitMask) k,Nat.leb k (length s)=false -> skipn k s=[]).
   { induction s;intros [|k] R;try discriminate;try reflexivity. exact (IHs k R). }
   unfold w,more in W. rewrite (Z _ _ L) in W.
   destruct size,field;try contradiction;discriminate. }
 assert (X:raw=originalUnits xs) by (symmetry;apply original_exact).
 assert (P:originalUnits (firstn i xs)=firstn i raw).
 { rewrite X. unfold originalUnits. now rewrite prefix_map. }
 assert (L:length (firstn i raw)=i).
 { rewrite <-P. unfold originalUnits. rewrite map_length. exact (rank_prefix xs K). }
 set (after:=saved++originalUnits (skipn size more)).
 assert (S:raw=firstn i raw++field++after).
 { pose proof (f_equal originalUnits (partition i xs)) as I.
   pose proof (f_equal originalUnits (partition size more)) as J.
   unfold originalUnits in I,J. rewrite map_concat in I,J. fold more in I.
   change (originalUnits w++originalUnits (skipn size more)=originalUnits more) in J.
   change (originalUnits (firstn i xs)++originalUnits more=originalUnits xs) in I.
   rewrite <-J,W,P,<-app_assoc in I. exact (eq_trans X (eq_sym I)). }
 change (width (item m (decodePayload (trim data)) (length (candidate d m data)))) with (length field).
 split.
 - pose proof (f_equal (@length nat) S) as T. rewrite !length_app,L,assoc in T.
   rewrite T. apply plus_left.
 - split.
   + pose proof (f_equal (@length nat) W) as T. unfold originalUnits in T.
     rewrite map_length,length_app in T.
     eapply trans;[exact (plus_left (length field) (length saved))|]. rewrite <-T.
     assert (Bnd:forall n (s:list UnitMask),length (firstn n s)<=n).
     { induction n;intros [|x s];cbn;auto using le_n_S,le_0_n. }
     apply Bnd.
   + exists d,data,after. split;[|reflexivity].
     pose proof (@translate_and_replace [] (firstn i raw) field after N) as T.
     rewrite L in T. change (complete (object i (i+length field))
       (firstn i raw++field++after) (firstn i raw) field after) in T.
     now rewrite <-S in T.
Qed.

Theorem every_native_token read raw pre t post :
 markdown read raw=pre++t::post ->
 let p:=flat_map slice pre in
 let loc:=DelimiterTrace.lookup (length p) (index (fun _=>true) 0 (markdown read raw)) in
 complete loc raw p (slice t) (flat_map slice post) /\
 exists c rest state,
   raw=p++c::rest /\ earliest c (peek rest) (lexicalStart c rest) /\
   t=tokenAt (firstn (tokenWidth (c::rest) (nextToken (names read raw) state (c::rest))) (c::rest))
             (op (nextToken (names read raw) state (c::rest))).
Proof.
 intros E p loc. split.
 - exact (@index_correct (names read raw) raw (fun _=>true) pre t post [] E eq_refl).
 - pose proof (proj1 (lexical_cover (names read raw) raw)) as L.
   unfold markdown in E. rewrite E in L.
   destruct (trace_dispatch _ _ _ _ _ _ L) as [c [tail [state [A [_ T]]]]].
   exists c,tail,state. split;[exact A|]. split;[apply actual_priority|exact T].
Qed.

(* Independent of all previous tokenization, including the old pair
   that may have disappeared in the middle of this edit. *)
Definition Reparsed read raw :=
 let es:=ReferenceSearch.declarations read raw in
 (forall r,DelimiterCuts.In r es ->
    exists a b,raw=a++ReferenceProgram.spelling r++b /\
       selected raw (length a) (length (ReferenceProgram.spelling r))=ReferenceProgram.spelling r) /\
 (forall other,ReferenceSelection.Collect read (ReferenceSearch.prepare read raw) other -> es=other) /\
 (forall other,Lexes (names read raw) None raw other -> other=markdown read raw) /\
 (forall pre t post,markdown read raw=pre++t::post ->
   let p:=flat_map slice pre in
   let loc:=DelimiterTrace.lookup (length p) (index (fun _=>true) 0 (markdown read raw)) in
   complete loc raw p (slice t) (flat_map slice post) /\
   exists c rest state,raw=p++c::rest /\ earliest c (peek rest) (lexicalStart c rest) /\
     t=tokenAt (firstn (tokenWidth (c::rest) (nextToken (names read raw) state (c::rest))) (c::rest))
               (op (nextToken (names read raw) state (c::rest)))) /\
 shielded (tape read raw)=HtmlProgram.applyMask (nativeShield (CallbackProgram.collect read) raw) /\
 (forall i len,option_map width (measured read raw i len)=
   mathWidthAt (firstn len (skipn i (shielded (tape read raw))))) /\
 (forall i len r,measured read raw i len=Some r ->
   i+width r<=length raw /\ width r<=len /\
   exists d tex rest,complete (object i (i+width r)) raw (firstn i raw)
        (candidate d (displayed r) tex) rest /\ payload r=decodePayload (trim tex)) /\
 (let '(fs,d):=EscapeProgram.run [EscapeProgram.enter] (fun _=>0) (EscapeEvents.program read raw) in
  forall p, EscapeOwnership.live fs p<=d p).

Theorem rebuilt read raw : Reparsed read raw.
Proof.
 unfold Reparsed. cbn zeta.
 split;[exact (@ReferenceRanges.delivered_range read raw)|].
 split;[exact (proj1 (proj2 (ReferenceSelection.declarations_from_source read raw)))|].
 split;[intros other H;exact (lexical_unique _ _ _ _ H _ (proj1 (lexical_cover _ _)))|].
 split;[intros;apply every_native_token;assumption|].
 split;[apply native_projection|]. split.
 - intros i len. unfold measured,window. rewrite exact_emission. unfold shielded.
   now rewrite suffix_map,prefix_map.
 - split;[intros i len r H;exact (@bounded_receipt read raw i len r H)|apply EscapeEvents.actual_counts].
Qed.

(* Use the exact lookup on the old root to issue the splice. No grant
   for the new root, replacement size or stable neighbours is assumed. *)
Theorem reissue read raw pre t post value :
 markdown read raw=pre++t::post ->
 let p:=flat_map slice pre in
 let loc:=DelimiterTrace.lookup (length p) (index (fun _=>true) 0 (markdown read raw)) in
 let new:=splice raw (LocationLoop.first loc) (DelimiterCuts.extent loc) value in
 new=p++value++flat_map slice post /\
 splice new (LocationLoop.first loc) (length value) (slice t)=raw /\
 Reparsed read new /\ Reparsed read (splice new (LocationLoop.first loc) (length value) (slice t)).
Proof.
 intros E p loc new. destruct (@every_native_token read raw pre t post E) as [[_ [_ [_ F]]] _].
 destruct (F value) as [W U]. split;[exact W|]. split;[exact U|]. split;apply rebuilt.
Qed.
Print Assumptions rebuilt.
Print Assumptions reissue.
