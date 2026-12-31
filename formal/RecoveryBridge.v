(* Position, live payload and serialization meet at an actual occurrence.
   There is no candidate string parameter in the exhausted-candidate
   branch. The render operation can observe precisely the clipped atoms. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering NativeEdit StringEditor
  SourceLex SourceMarkup LocationLoop DelimiterLocation DelimiterCuts DelimiterTrace
  FormulaWriterProgram FormulaLocation FormulaCodec CellSpellingProgram CellSpelling
  OwnerPath OwnerReplay RecoveryPath RecoveryTotal ObjectBinding.

Definition recover isolated live rows proposals a z base runs (write:list Atom->Text) :=
 chooseGap isolated live rows proposals (write (liveUnits a z base runs)).

Theorem live_slice isolated live rows proposals a z base runs write pre part tail :
 Failed isolated live rows proposals ->
 a=base+length pre -> z=base+(length pre+length part) ->
 all runs=pre++part++tail ->
 recover isolated live rows proposals a z base runs write=write part.
Proof.
 intros H A Z E. unfold recover. rewrite (rejected_gap_live _ _ _ _ _ H).
 now rewrite A,Z,!add_base,E,exact_slice.
Qed.

(* A new candidate can change the response only if it carries a full
   projected match. In particular more unverified proposals cannot
   change any bit of the output. *)
Theorem no_unchecked_choice isolated live rows proposals a z base runs write :
 let result:=recover isolated live rows proposals a z base runs write in
 (exists t, accepted isolated live rows t /\ result=wire t) \/
 result=write (interval (a-base) (z-base) (all runs)).
Proof.
 unfold recover. destruct (choose_exact isolated live rows proposals (write (liveUnits a z base runs)))
   as [[pre [t [post [_ [_ H]]]]]|[_ R]].
 - left. now exists t.
 - right. now rewrite R,clip_exact.
Qed.

(* The data string is the Source observation in the TeX branch. This
   specializes the bare, single-formula branch, before outer CSS or
   link wrappers. Other channels still pass through the normal writer. *)
Definition bareFormula display (xs:list Atom) :=
 match xs with
 | (f,_)::[]=>match dispatch f with TeX=>formulaText display (properties f) | _=>[] end
 | _=>[] end.

Theorem recovered_formula isolated live rows proposals base runs pre tail
    fixed glyph display tex suffix front outer :
 Failed isolated live rows proposals ->
 all runs=pre++(meta false true true fixed tex,glyph)::tail ->
 let emitted:=recover isolated live rows proposals (base+length pre) (base+(length pre+1))
                 base runs (bareFormula display) in
 emitted=formulaText display tex /\
 (forall refs prior,nextToken refs prior (emitted++suffix)=take (length emitted) (Equation display tex)) /\
 mathWidthAt (emitted++suffix)=Some (length emitted) /\
 complete (shift (length outer) (object (length front) (length front+length emitted)))
          ((outer++front)++emitted++suffix) (outer++front) emitted suffix.
Proof.
 intros R X emitted.
 pose proof (@live_slice isolated live rows proposals _ _ base runs (bareFormula display)
          pre [(meta false true true fixed tex,glyph)] tail R eq_refl eq_refl X) as K. assert (P:emitted=formulaText display tex) by exact K. rewrite P.
 split;[reflexivity|]. split.
 - intros refs prior. apply full_round_trip.
 - exact (@writer_occurrence display tex suffix front outer).
Qed.

(* An old occurrence and a new selection can have unrelated widths.
   The projected ordinal supplies the old spelling. Live fragments
   supply the new one. Prefix, suffix and inverse all use that same cut. *)
Theorem projected_recovery refs raw left t right id observed a
    isolated live rows proposals start stop base runs write pre part tail :
 let ts:=tokens refs raw in
 ts=left++t::right -> identityOf t=Some id ->
 RecoveryTotal.nth (project (entries ts 0) observed) (ordinal left)=Some (Some a) ->
 Failed isolated live rows proposals ->
 start=base+length pre -> stop=base+(length pre+length part) ->
 all runs=pre++part++tail ->
 let tok:=lookup a (index (fun _=>true) 0 ts) in
 let value:=recover isolated live rows proposals start stop base runs write in
 let result:=splice raw (first tok) (extent tok) value in
 RecoveryTotal.nth observed (ordinal left)=Some (Some id) /\
 selected raw (first tok) (extent tok)=slice t /\
 result=flat_map slice left++write part++flat_map slice right /\
 splice result (first tok) (length value) (slice t)=raw.
Proof.
 intros ts E I P H A Z D tok value result.
 destruct (@bound_occurrence refs raw left t right id observed a E I P)
   as [O [_ [_ [S W]]]]. fold ts in S,W. fold tok in S,W.
 assert (V:value=write part) by (unfold value;eapply live_slice;eassumption).
 split;[exact O|]. split;[exact S|]. unfold result.
 rewrite V. apply W.
Qed.
Print Assumptions live_slice.
Print Assumptions no_unchecked_choice.
Print Assumptions recovered_formula.
Print Assumptions projected_recovery.
