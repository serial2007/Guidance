(* A single, physical rule can be in a group of identical silent rows.
   Its ordinal in that group is the only key relating a structural LF
   to the spelling, even when the replacement removes adjacent padding. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor Native NativeEdit Rank Balance
 Bridge Selection Damage Restriction Reload ScopeBoundaries BreakProgram BreakOwnership
 RuleProgram RuleOwnerProgram RuleOwnership RuleWrite RuleSeam.
Require SeamReparse RuleHistory SourceBlocks.

Definition boundRow prefix marker:=
 row (length (prefix:Text)) (length prefix+length (marker:Text)).
Theorem one_occurrence block base band prior ranks tail after p body prefix marker suffix :
 candidate marker=true -> length prior=length ranks -> length tail=length after ->
 points base band block=ranks++p::after ->
 let target:=boundRow prefix marker in
 let bindings:=bind (prior++target::tail) (points base band block) in
 gather (prefix++marker++suffix) bindings p 1 (LF::body) None=Some [target] /\
 selected (prefix++marker++suffix) (left target) (right target-left target)=marker.
Proof.
 intros M L T B target bindings. split.
 - apply gather_exact. apply Take.
   + exact (@binding_occurrence target p prior ranks tail after base band block L T B).
   + unfold target,boundRow. cbn [left right].
     destruct marker;[discriminate|]. cbn [length]. rewrite <-plus_n_Sm. apply le_n_S,plus_left.
   + unfold target,boundRow. cbn [right]. rewrite !length_app,assoc. apply plus_left.
   + exact I.
   + constructor.
 - unfold target,boundRow. cbn [left right]. rewrite sub_plus. apply copy_exact.
Qed.
Theorem one_publication read block base band prior ranks tail after p body last marker suffix a b terminal :
 candidate marker=true -> oneLine last ->
 length prior=length ranks -> length tail=length after ->
 points base band block=ranks++p::after ->
 let position:=last++breaks a in
 let target:=boundRow position marker in
 let bindings:=bind (prior++target::tail) (points base band block) in
 let old:=breaks a++marker++breaks b in
 let source:=last++old++suffix in
 let value:=replacement true true terminal a b in
 let out:=last++value++suffix in
 get source (length last-1)<>13 ->
 gather source bindings p 1 (LF::body) None=Some [target] /\
 selected source (left target) (right target-left target)=marker /\
 submitAll source 0 (Change last old value (Tail suffix)) (Some (0,[]))=Some out /\
 splice out (length last) (length value) old=source /\
 physical out=last::[]::physical (breaks (extra a+extra b)++suffix) /\
 SeamReparse.Reparsed read out.
Proof.
 intros C Q L T B position target bindings old source value out Cut.
 pose proof (one_occurrence block base band prior ranks tail after p body position marker (breaks b++suffix)
             C L T B) as A. cbn zeta in A.
 assert (S:source=position++marker++breaks b++suffix) by
    (unfold source,position,old;now rewrite <-!app_assoc).
 rewrite <-S in A. destruct A as [G M].
 destruct (@real_rule_write last marker suffix a b true true terminal C Cut) as [E I].
 split;[exact G|]. split;[exact M|]. split;[exact E|]. split;[exact I|].
 split;[apply interior_gap,Q|apply SeamReparse.rebuilt].
Qed.
(* A physical separator with a nonempty or in-table owner cannot lend
   its position to the binding, regardless of the source candidates. *)
Theorem not_a_rule block base t :
 (width (block base)<>1 \/ grid (block base)=true \/ ruler (block base)=false) ->
 points base (LF::t) block=points (S base) t block.
Proof.
 intro H. cbn [points]. rewrite self_equal. destruct (andb _ _) eqn:E;[|reflexivity].
 apply eligible in E. intuition congruence.
Qed.
Print Assumptions one_publication.
Print Assumptions not_a_rule.
