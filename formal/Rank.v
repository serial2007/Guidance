(* Structural costs, not wall-clock time. The external size of a binary
   tree is its number of null children, equal to the number of nodes + 1. *)
Set Implicit Arguments.
Lemma trans a b c : a <= b -> b <= c -> a <= c.
Proof. intros A B. induction B; auto using le_S. Qed.
Lemma plus_left x y : x <= x+y.
Proof. induction x; simpl; [apply le_0_n | now apply le_n_S]. Qed.
Lemma plus_both x y a b : x <= y -> a <= b -> x+a <= y+b.
Proof.
  intros L R. induction L.
  - induction x; simpl; [exact R|now apply le_n_S].
  - simpl. now apply le_S.
Qed.

Fixpoint floorBound (h:nat) : nat :=
  match h with 0 => 1 | S 0 => 1 | S (S k) => floorBound k + floorBound k end.
Lemma monotone h : floorBound h <= floorBound (S h).
Proof.
  revert h. fix IH 1. intros [|[|k]]; [constructor|apply le_S; constructor|].
  apply plus_both; exact (IH k).
Qed.
Inductive AVL : nat -> nat -> Prop :=
| Empty : AVL 0 1
| Equal h x y : AVL h x -> AVL h y -> AVL (S h) (x+y)
| TallLeft h x y : AVL (S h) x -> AVL h y -> AVL (S (S h)) (x+y)
| TallRight h x y : AVL h x -> AVL (S h) y -> AVL (S (S h)) (x+y).
Theorem height_bound h leaves : AVL h leaves -> floorBound h <= leaves.
Proof.
  intro A. induction A as [|h x y L IH R J|h x y L IH R J|h x y L IH R J].
  - constructor.
  - destruct h.
    + exact (trans IH (plus_left x y)).
    + apply plus_both; eapply trans; [apply monotone|exact IH|apply monotone|exact J].
  - apply plus_both; [exact (trans (monotone h) IH)|exact J].
  - apply plus_both; [exact IH|exact (trans (monotone h) J)].
Qed.

(* A summary-guided rank lookup takes at most one child at a time.
   The worst case has a single-node drop in height at every step. *)
Inductive Descent : nat -> nat -> Prop :=
| Stop h : Descent h 0
| LeftOrRight h cost : Descent h cost -> Descent (S h) (S cost)
| Shorter h cost : Descent h cost -> Descent (S (S h)) (S cost).
Lemma path_bound h cost : Descent h cost -> cost <= h.
Proof. intros D. induction D; auto using le_0_n,le_n_S,le_S. Qed.
Theorem lookup_log h n cost :
  AVL h (S n) -> Descent h cost -> floorBound cost <= S n.
Proof.
  intros A D. eapply trans; [|exact (height_bound A)].
  pose proof (path_bound D) as L. clear D A. induction L; [constructor|].
  apply trans with (floorBound m); auto using monotone.
Qed.
Theorem two_boundaries h left right :
  Descent h left -> Descent h right -> left+right <= h+h.
Proof. intros L R. exact (plus_both (path_bound L) (path_bound R)). Qed.

(* Producing k results cannot be sublinear in k. Every emitted item
   incurs at least one output step, regardless of the index. *)
Inductive Enumeration : nat -> nat -> Prop :=
| Done : Enumeration 0 0
| Seek k cost : Enumeration k cost -> Enumeration k (S cost)
| Emit k cost : Enumeration k cost -> Enumeration (S k) (S cost).
Theorem output_bound k cost : Enumeration k cost -> k <= cost.
Proof. intro H. induction H; auto using le_n,le_n_S,le_S. Qed.
Print Assumptions height_bound.
Print Assumptions lookup_log.
Print Assumptions output_bound.

Require Import Kernel Rendering.

(* These are the translated C++ predicates. Reversing either min/max or
   using strict comparison at equal marker widths breaks the proof. *)
Lemma or_le a b w : Nat.leb a b=true ->
  orb (Nat.leb a w) (Nat.leb b w) = Nat.leb a w.
Proof.
  intro H. destruct (Nat.leb b w) eqn:B.
  - now rewrite (leb_chain _ _ _ H B).
  - now destruct (Nat.leb a w).
Qed.
Lemma or_ge a b w : Nat.leb a b=true ->
  orb (Nat.leb w a) (Nat.leb w b) = Nat.leb w b.
Proof.
  intro H. destruct (Nat.leb w a) eqn:A.
  - now rewrite (leb_chain _ _ _ A H).
  - reflexivity.
Qed.
Lemma flip_or a b : orb a b = orb b a.
Proof. now destruct a,b. Qed.
Theorem opener_pruning a b w :
  openerHere (shortestOpener a b) w = orb (Nat.leb a w) (Nat.leb b w).
Proof.
  unfold openerHere, shortestOpener. destruct (Nat.leb a b) eqn:H.
  - symmetry; now apply or_le.
  - rewrite flip_or. symmetry. apply or_le. now apply swap_order.
Qed.
Theorem closer_pruning a b w :
  closerHere (longestCloser a b) w = orb (Nat.leb w a) (Nat.leb w b).
Proof.
  unfold closerHere, longestCloser. destruct (Nat.leb a b) eqn:H.
  - symmetry. now apply or_ge.
  - rewrite flip_or. symmetry. apply or_ge. now apply swap_order.
Qed.

(* Full search subtrees either fail in one admission check or descend to
   one leaf. A lower bound can split at most one subtree per level. *)
Inductive Guided : nat -> nat -> Prop :=
| Check h : Guided h 1
| Take h n : Guided h n -> Guided (S h) (S (S n))
| TakeShort h n : Guided h n -> Guided (S (S h)) (S (S n)).
Theorem guided_cost h n : Guided h n -> n <= S (h+h).
Proof.
  intro G. induction G.
  - apply le_n_S. apply le_0_n.
  - simpl. rewrite <- plus_n_Sm. exact (le_n_S _ _ (le_n_S _ _ IHG)).
  - apply le_n_S. simpl. rewrite <- !plus_n_Sm.
    apply le_S. apply le_S. now apply le_n_S.
Qed.
Print Assumptions opener_pruning.
Print Assumptions closer_pruning.
Print Assumptions guided_cost.
