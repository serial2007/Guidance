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

Inductive AVL : nat -> nat -> Prop :=
| Empty : AVL 0 1
| Equal h x y : AVL h x -> AVL h y -> AVL (S h) (x+y)
| TallLeft h x y : AVL (S h) x -> AVL h y -> AVL (S (S h)) (x+y)
| TallRight h x y : AVL h x -> AVL (S h) y -> AVL (S (S h)) (x+y).

(* A summary-guided rank lookup takes at most one child at a time.
   The worst case has a single-node drop in height at every step. *)
Inductive Descent : nat -> nat -> Prop :=
| Stop h : Descent h 0
| LeftOrRight h cost : Descent h cost -> Descent (S h) (S cost)
| Shorter h cost : Descent h cost -> Descent (S (S h)) (S cost).

(* Producing k results cannot be sublinear in k. Every emitted item
   incurs at least one output step, regardless of the index. *)
Inductive Enumeration : nat -> nat -> Prop :=
| Done : Enumeration 0 0
| Seek k cost : Enumeration k cost -> Enumeration k (S cost)
| Emit k cost : Enumeration k cost -> Enumeration (S k) (S cost).

Require Import Kernel Rendering.

(* These are the translated C++ predicates. Reversing either min/max or
   using strict comparison at equal marker widths breaks the proof. *)

(* Full search subtrees either fail in one admission check or descend to
   one leaf. A lower bound can split at most one subtree per level. *)
Inductive Guided : nat -> nat -> Prop :=
| Check h : Guided h 1
| Take h n : Guided h n -> Guided (S h) (S (S n))
| TakeShort h n : Guided h n -> Guided (S (S h)) (S (S n)).
