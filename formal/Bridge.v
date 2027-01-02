(* Bridge descends exactly the taller spine, then repairs the path.
   Its cost is measured in calls, including the successful base case. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Rank FenceLookup RankProgram NativeRank TreeProgram Balance.
Set Implicit Arguments.

Lemma max_comm a b : Nat.max a b=Nat.max b a.
Proof. revert b. induction a;intros [|b];simpl;auto. Qed.

(* An insertion grows only the affected child. Repair cannot decrease
   the height of its old parent. In the rotation case the new maximum
   has to be strictly greater than the previous maximum. *)

(* Symmetric form of cost <= 1 + |hl - hr|, without subtraction. *)
Definition bridgeBound a b k :=
  (b<=a -> k+b<=S a) /\ (a<=b -> k+a<=S b).
Lemma no_cycle m : S m<=m -> False.
Proof. induction m;intro H; [inversion H|exact (IHm (le_S_n _ _ H))]. Qed.

Lemma le_choice a b : a<=b \/ b<=a.
Proof.
  revert b. induction a;intros [|b];auto using le_0_n.
  destruct (IHa b);auto using le_n_S.
Qed.
