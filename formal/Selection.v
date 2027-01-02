From Corelib Require Import Lists.ListDef.
Require Import Kernel EditRender Operations Rendering StringEditor NativeEdit Anchor.
Set Implicit Arguments.

(* All integer positions are decoded before the transition. A negative
   endpoint is represented by None. Actual widget lengths satisfy n<=limit. *)
Definition rebased limit n p a b k right :=
  nativeAnchor limit (Some n) (Some p) (Some a) (Some b) (Some k) right.
Lemma add_right a b k : Nat.leb a b=true -> Nat.leb (a+k) (b+k)=true.
Proof.
  rewrite (comm a k),(comm b k). induction k; simpl; auto.
Qed.
Lemma add_within a b limit :
  Nat.leb a limit=true -> Nat.leb b (limit-a)=true -> Nat.leb (a+b) limit=true.
Proof.
  revert limit. induction a; intros [|m]; simpl; try discriminate; auto.
Qed.
Lemma split_order a b : Nat.leb a b=true -> a + (b-a) = b.
Proof.
  revert b. induction a; intros [|b]; simpl; try discriminate; auto.
Qed.

(* Ordinary selections use inward affinity; zero-width edits and both
   endpoints of the replaced range share the same insertion seam. *)

Definition relocate limit n a b k anchor focus :=
  let forward := Nat.leb anchor focus in
  match rebased limit n anchor a b k forward,
        rebased limit n focus a b k (Nat.leb focus anchor) with
  | Some l,Some r =>
      if forward then Some (l,upperEdge l r)
      else Some (upperEdge r l,r)
  | _,_ => None
  end.
