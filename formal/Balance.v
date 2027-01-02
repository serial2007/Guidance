(* TreeProgram is produced from the unique_ptr assignments in ranktree.h.
   Keep both identity and eligibility. Equality of counts alone cannot
   detect a permutation of equal-width fences. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Restriction
  Rank FenceLookup RankProgram NativeRank TreeProgram.
Set Implicit Arguments.

Definition Item := (nat*bool)%type.
Fixpoint order t : list Item :=
  match t with
  | Leaf => []
  | Node a i p b => order a ++ (i,p)::order b
  end.

Lemma max_forward a b : a <= b -> Nat.max a b=b.
Proof.
  revert b. induction a as [|a IH];intros [|b] H;try reflexivity;[inversion H|].
  cbn. now rewrite (IH b (le_S_n _ _ H)).
Qed.
Lemma max_reverse a b : b <= a -> Nat.max a b=a.
Proof.
  revert b. induction a as [|a IH];intros [|b] H;try reflexivity;[inversion H|].
  cbn. now rewrite (IH b (le_S_n _ _ H)).
Qed.
Lemma max_up a b z : a<=z -> b<=z -> Nat.max a b<=z.
Proof.
  revert b z. induction a; intros [|b] [|z] A B; simpl; auto; try solve [inversion A].
  apply le_n_S,IHa; apply le_S_n;assumption.
Qed.
Lemma le_bool a b : a<=b <-> Nat.leb a b=true.
Proof.
  split.
  - intro H. induction H; auto using leb_refl,leb_step.
  - revert b. induction a;intros [|b] H;try discriminate; auto using le_0_n,le_n_S.
Qed.
Lemma both_way a b : a<=b -> b<=a -> a=b.
Proof.
  revert b. induction a;intros [|b] x y;try reflexivity;try solve [inversion x|inversion y].
  f_equal. apply IHa;auto using le_S_n.
Qed.

Lemma never_self a : Nat.ltb a a=false.
Proof. apply less_false,leb_refl. Qed.

Definition oneStep a b := b=a \/ b=S a.
Definition rotation l i p r h t :=
  balanced t /\ order t=order l ++ (i,p)::order r /\ oneStep h (levels t).

Ltac inorder := cbn [order]; repeat (rewrite <-app_assoc;cbn [app]);reflexivity.
