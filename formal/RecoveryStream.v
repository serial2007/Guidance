(* Compose the clipped fallback with a complete mixed document. Both
   wings are serialized independently, with no hidden separation token.
   No input observation supplies the new parser's boundaries or keys. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations SourceLex SourceMarkup ObjectBinding
 RecoveryPath RecoveryTotal CellSpellingProgram CellSpelling RecoveryBridge
 FormulaWriterProgram ObjectStream.

Lemma join a b : wire (a++b)=wire a++wire b.
Proof.
 unfold wire. induction a as [|i t IH];[reflexivity|].
 cbn [app flat_map]. now rewrite IH,app_assoc.
Qed.
Definition keys items := map (fun i=>Some (wanted i)) items.

Theorem replace_stream refs before removed after added :
 let old:=wire (before++removed++after) in
 let a:=length (wire before) in
 let n:=length (wire removed) in
 let next:=splice old a n (wire added) in
 selected old a n=wire removed /\
 next=wire before++wire added++wire after /\
 readObjects refs next=keys (before++added++after) /\
 splice next a (length (wire added)) (wire removed)=old /\
 readObjects refs (splice next a (length (wire added)) (wire removed))=
  keys (before++removed++after).
Proof.
 cbn zeta. rewrite !join,!write_exact.
 split;[apply copy_exact|]. split;[reflexivity|].
 rewrite <-!join. split;[apply all_payloads|]. split;[reflexivity|apply all_payloads].
Qed.

Definition clippedFormula display separate force (xs:list Atom) :=
 match xs with
 | (f,_)::[]=>match dispatch f with
    | TeX=>spell display separate force (properties f) | _=>[] end
 | _=>[] end.
Theorem recover_in_stream refs before removed after separate force
    isolated live rows proposals base runs pre tail fixed glyph display tex :
 Failed isolated live rows proposals ->
 all runs=pre++(meta false true true fixed tex,glyph)::tail ->
 let old:=wire (before++removed++after) in
 let a:=length (wire before) in let n:=length (wire removed) in
 let replacement:=recover isolated live rows proposals
       (base+length pre) (base+(length pre+1)) base runs (clippedFormula display separate force) in
 let next:=splice old a n replacement in
 readObjects refs next=keys (before++Math display separate force tex::after) /\
 next=wire before++replacement++wire after /\
 splice next a (length replacement) (wire removed)=old /\
 readObjects refs (splice next a (length replacement) (wire removed))=
    keys (before++removed++after).
Proof.
 intros R X old a n replacement next.
 pose proof (@live_slice isolated live rows proposals _ _ base runs
     (clippedFormula display separate force)
     pre [(meta false true true fixed tex,glyph)] tail R eq_refl eq_refl X) as H.
 set (one:=[Math display separate force tex]).
 assert (E:replacement=wire one).
 { unfold one,wire. cbn [flat_map]. rewrite ScopeBoundaries.append_nil. exact H. }
 unfold next. rewrite E.
 destruct (replace_stream refs before removed after one) as [_ [A [B [C D]]]].
 exact (conj B (conj A (conj C D))).
Qed.
Print Assumptions replace_stream.
Print Assumptions recover_in_stream.
