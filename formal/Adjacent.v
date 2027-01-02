(* Two changes live in different coordinate systems. The first writes
   [a,a+k) in the intermediate string, the second removes [b,b+m)
   there. Only intersecting or touching intervals have a single owner. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor Rank FenceLookup Balance
  Bridge Selection Restriction NativeEdit.
Set Implicit Arguments.
Definition touches a k b m := b<=a+k /\ a<=b+m.
Definition inside i a z := a<=i /\ i<z.

Lemma before_or_at a b : a<b \/ b<=a.
Proof.
  destruct (Nat.ltb a b) eqn:A;[left;now apply le_bool|right;apply le_bool;now apply Restriction.less_true].
Qed.

Require Import MergeProgram Reload.
Lemma middle_cut (s:Text) l r : l<=r ->
  firstn l s ++ selected s l (r-l) ++ skipn r s=s.
Proof.
  intro K. rewrite app_assoc, <-concat_firstn,(split_order _ _ (proj1 (le_bool _ _) K)).
  apply take_drop.
Qed.
