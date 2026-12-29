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
Lemma sub_right a b n :
  Nat.leb a b=true -> Nat.leb b n=true -> Nat.leb a (n-(b-a))=true.
Proof.
  intros L R.
  assert (B : b-(b-a)=a).
  { pose proof (sub_plus (b-a) a) as H.
    rewrite (comm (b-a) a), (split_order _ _ L) in H. exact H. }
  pose proof (sub_le _ _ (b-a) R) as H. now rewrite B in H.
Qed.
Theorem inside_final_string limit n p a b k right next :
  Nat.leb n limit=true ->
  rebased limit n p a b k right = Some next ->
  Nat.leb next (n-(b-a)+k)=true /\ Nat.leb (n-(b-a)+k) limit=true.
Proof.
  intros M. unfold rebased, nativeAnchor,validReplacement.
  destruct (Nat.leb p n) eqn:P, (Nat.leb a b) eqn:L, (Nat.leb b n) eqn:R,
    (Nat.leb k (limit-(n-(b-a)))) eqn:K; cbn [Nat.leb andb]; try discriminate.
  intro H. split.
  - injection H as H. subst next.
    destruct (Nat.ltb b p).
    + apply add_right, sub_le. exact P.
    + destruct (Nat.leb a p) eqn:A.
      * destruct right.
        -- apply add_right. exact (sub_right a b n L R).
        -- rewrite <- plus_n_O. exact (leb_chain _ _ _ (sub_right a b n L R) (le_plus _ _)).
      * exact (leb_chain _ _ _ (swap_order _ _ A)
                (leb_chain _ _ _ (sub_right a b n L R) (le_plus _ _))).
  - apply add_within; [|exact K].
    assert (Z : forall d, Nat.leb (n-d) n=true).
    { intro d. clear -d n. revert n. induction d; intros [|n]; simpl; auto using leb_step,leb_refl. }
    exact (leb_chain _ _ _ (Z _) M).
Qed.

(* Ordinary selections use inward affinity; zero-width edits and both
   endpoints of the replaced range share the same insertion seam. *)
Theorem collapsed_right n k limit a :
  Nat.leb a n=true -> Nat.leb n limit=true -> Nat.leb k (limit-n)=true ->
  rebased limit n a a a k true = Some (a+k).
Proof.
  intros A B C. unfold rebased,nativeAnchor,validReplacement.
  assert (D : a-a=0) by (clear; induction a; simpl; auto).
  assert (E : Nat.ltb a a=false) by (clear; induction a; simpl; auto).
  rewrite D. replace (n-0) with n by (destruct n;reflexivity).
  now rewrite A,C,E,leb_refl.
Qed.
Print Assumptions inside_final_string.
Print Assumptions collapsed_right.

Definition relocate limit n a b k anchor focus :=
  let forward := Nat.leb anchor focus in
  match rebased limit n anchor a b k forward,
        rebased limit n focus a b k (Nat.leb focus anchor) with
  | Some l,Some r =>
      if forward then Some (l,upperEdge l r)
      else Some (upperEdge r l,r)
  | _,_ => None
  end.
Lemma greater_in x y n :
  Nat.leb x n=true -> Nat.leb y n=true -> Nat.leb (upperEdge x y) n=true.
Proof. unfold upperEdge. destruct (Nat.leb x y); auto. Qed.
Theorem both_endpoints limit n a b k anchor focus i j :
  Nat.leb n limit=true ->
  relocate limit n a b k anchor focus=Some (i,j) ->
  Nat.leb i (n-(b-a)+k)=true /\ Nat.leb j (n-(b-a)+k)=true.
Proof.
  intro M. unfold relocate.
  destruct (rebased limit n anchor a b k (Nat.leb anchor focus)) as [l|] eqn:L; [|discriminate].
  destruct (rebased limit n focus a b k (Nat.leb focus anchor)) as [r|] eqn:R; [|discriminate].
  pose proof (proj1 (@inside_final_string limit n anchor a b k _ l M L)) as A.
  pose proof (proj1 (@inside_final_string limit n focus a b k _ r M R)) as B.
  destruct (Nat.leb anchor focus); intro H; inversion H; subst; auto using greater_in.
Qed.
Print Assumptions both_endpoints.

Lemma upper_keeps a b : Nat.leb a (upperEdge a b)=true.
Proof. unfold upperEdge. destruct (Nat.leb a b) eqn:Q; [exact Q|apply leb_refl]. Qed.
Theorem preserves_direction limit n a b k anchor focus i j :
  relocate limit n a b k anchor focus=Some (i,j) ->
  if Nat.leb anchor focus then Nat.leb i j=true else Nat.leb j i=true.
Proof.
  unfold relocate.
  destruct (rebased limit n anchor a b k (Nat.leb anchor focus)) as [l|] eqn:L; [|discriminate].
  destruct (rebased limit n focus a b k (Nat.leb focus anchor)) as [r|] eqn:R; [|discriminate].
  destruct (Nat.leb anchor focus); intro H; inversion H; subst; apply upper_keeps.
Qed.
Lemma collapse_inner a high k :
  Nat.leb a high=true -> Nat.leb high (a+k)=true ->
  upperEdge (a+k) high = a+k.
Proof.
  intros L R. unfold upperEdge. destruct (Nat.leb (a+k) high) eqn:H; [|reflexivity].
  clear L. generalize dependent high. generalize (a+k). clear. intro n.
  induction n; intros [|h]; simpl; intros; try discriminate; auto.
Qed.
Print Assumptions preserves_direction.
Print Assumptions collapse_inner.
