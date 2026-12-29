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
Lemma order_size t : length (order t)=nodes t.
Proof.
  induction t as [|l L i b r R];[reflexivity|].
  cbn [order]. rewrite length_app,size_step. cbn [length]. now rewrite L,R,<-plus_n_Sm.
Qed.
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
Lemma flip_adj a b : adjacent a b -> adjacent b a.
Proof. unfold adjacent. intuition. Qed.
Lemma close_sides a b : adjacent a b <-> (a<=S b /\ b<=S a).
Proof.
  split.
  - unfold adjacent. intros [E|[E|E]];subst;split;auto using le_S,le_n.
  - revert b. induction a;intros [|b] [L R].
    + now left.
    + inversion R;[now right;right|inversion H0].
    + inversion L;[now right;left|inversion H0].
    + destruct (IHa b (conj (le_S_n _ _ L) (le_S_n _ _ R))) as [E|[E|E]];
        subst; unfold adjacent;auto.
Qed.
Lemma right_small a b : adjacent a b -> a<=S b.
Proof. intro H; exact (proj1 (proj1 (close_sides _ _) H)). Qed.
Lemma left_small a b : adjacent a b -> b<=S a.
Proof. intro H; exact (proj2 (proj1 (close_sides _ _) H)). Qed.
Lemma not_further a b : heavy a b=false <-> a<=S b.
Proof. unfold heavy. split; intro H. apply le_bool. now apply less_true. apply less_false,le_bool; assumption. Qed.
Lemma further a b : heavy a b=true <-> S (S b)<=a.
Proof. unfold heavy,Nat.ltb. split; apply le_bool. Qed.
Lemma sizes_of_children a b h :
  adjacent a b -> S (Nat.max a b)=S (S h) ->
  (a=S h /\ b=S h) \/ (a=S h /\ b=h) \/ (a=h /\ b=S h).
Proof.
  intros [E|[E|E]];subst;rewrite ?max_same,?(proj1 (max_step _)),?(proj2 (max_step _));intuition congruence.
Qed.
Lemma before_next a : Nat.ltb a (S a)=true.
Proof. unfold Nat.ltb. apply leb_refl. Qed.
Lemma after_prior a : Nat.ltb (S a) a=false.
Proof. apply less_false,leb_step,leb_refl. Qed.
Lemma never_self a : Nat.ltb a a=false.
Proof. apply less_false,leb_refl. Qed.
Lemma nested a b h :
  adjacent a b -> S (Nat.max a b)=S h ->
    adjacent h a /\ adjacent b h /\ Nat.max h a=h /\ Nat.max b h=h.
Proof.
  intros E H. injection H as H. subst h. destruct E as [D|[D|D]];subst.
  all: rewrite ?max_same,?(proj1 (max_step _)),?(proj2 (max_step _)),?max_same;
    unfold adjacent;intuition.
  apply (proj1 (max_step _)).
Qed.
Definition oneStep a b := b=a \/ b=S a.
Definition rotation l i p r h t :=
  balanced t /\ order t=order l ++ (i,p)::order r /\ oneStep h (levels t).

Ltac inorder := cbn [order]; repeat (rewrite <-app_assoc;cbn [app]);reflexivity.
Lemma outer_left l i p r :
  balanced l -> balanced r -> levels l=S (S (levels r)) ->
  rotation l i p r (levels l) (balance l i p r).
Proof.
  intros L R H. unfold balance.
  assert (G:heavy (levels l) (levels r)=true) by (apply further; now rewrite H).
  rewrite G. destruct l as [|a x b c]; [discriminate|].
  cbn [levels] in H|-*. rewrite H. destruct L as [A [C D]].
  cbn [leftHeight rightHeight]. unfold rotation.
  destruct (sizes_of_children D H) as [[E F]|[[E F]|[E F]]].
  - rewrite E,F,never_self. cbn [rotateRight].
    split; [cbn [balanced levels]; rewrite E,F,(proj2 (max_step _)); unfold adjacent; intuition|].
    split;[inorder|]. cbn [levels]. rewrite E,F,(proj2 (max_step _)),(proj1 (max_step _)). now right.
  - rewrite E,F,after_prior. cbn [rotateRight].
    split; [cbn [balanced levels]; rewrite E,F,max_same;unfold adjacent;intuition|].
    split;[inorder|]. cbn [levels]. rewrite E,F,!max_same. now left.
  - rewrite E,F,before_next. destruct c as [|u j q v];[discriminate|].
    cbn [levels] in F. destruct C as [U [V Z]].
    destruct (nested Z F) as [H1 [H2 [H3 H4]]].
    cbn [rotateLeft rotateRight].
    split; [cbn [balanced levels];rewrite E,H3,H4;unfold adjacent in *;intuition|].
    split;[inorder|]. cbn [levels]. rewrite E,H3,H4,max_same. now left.
Qed.

Lemma outer_right l i p r :
  balanced l -> balanced r -> levels r=S (S (levels l)) ->
  rotation l i p r (levels r) (balance l i p r).
Proof.
  intros L R H. unfold balance.
  assert (G:heavy (levels r) (levels l)=true) by (apply further; now rewrite H).
  assert (J:heavy (levels l) (levels r)=false).
  { apply not_further. rewrite H. auto using le_S,le_n. }
  rewrite G,J. destruct r as [|a x b c]; [discriminate|].
  cbn [levels] in H|-*. rewrite H. destruct R as [A [C D]].
  cbn [leftHeight rightHeight]. unfold rotation.
  destruct (sizes_of_children D H) as [[E F]|[[E F]|[E F]]].
  - rewrite E,F,never_self. cbn [rotateLeft].
    split; [cbn [balanced levels]; rewrite E,F,(proj1 (max_step _)); unfold adjacent; intuition|].
    split;[inorder|]. cbn [levels]. rewrite E,F,(proj1 (max_step _)),(proj2 (max_step _)). now right.
  - rewrite E,F,before_next. destruct a as [|u j q v];[discriminate|].
    cbn [levels] in E. destruct A as [U [V Z]].
    destruct (nested Z E) as [H1 [H2 [H3 H4]]].
    cbn [rotateLeft rotateRight].
    split; [cbn [balanced levels];rewrite F,H3,H4;unfold adjacent in *;intuition|].
    split;[inorder|]. cbn [levels]. rewrite F,H3,H4,max_same. now left.
  - rewrite E,F,after_prior. cbn [rotateLeft].
    split; [cbn [balanced levels]; rewrite E,F,max_same;unfold adjacent;intuition|].
    split;[inorder|]. cbn [levels]. rewrite E,F,!max_same. now left.
Qed.
Lemma unrotated l i p r : adjacent (levels l) (levels r) -> balance l i p r=Node l i p r.
Proof.
  intros H. unfold balance. rewrite (proj2 (not_further _ _) (right_small H)),
    (proj2 (not_further _ _) (left_small H)). reflexivity.
Qed.
Lemma restore l i p r : balanced l -> balanced r ->
  levels l<=S (S (levels r)) -> levels r<=S (S (levels l)) ->
  rotation l i p r (Nat.max (levels l) (levels r)) (balance l i p r).
Proof.
  intros L R A B.
  destruct (heavy (levels l) (levels r)) eqn:Y.
  - apply further in Y. pose proof (both_way A Y) as H.
    rewrite (max_reverse (trans (le_S _ _ (le_S _ _ (le_n _))) Y)).
    now apply outer_left.
  - destruct (heavy (levels r) (levels l)) eqn:Z.
    + apply further in Z. pose proof (both_way B Z) as H.
      rewrite (max_forward (trans (le_S _ _ (le_S _ _ (le_n _))) Z)).
      now apply outer_right.
    + apply not_further in Y,Z.
      assert (K:adjacent (levels l) (levels r)) by now apply close_sides.
      rewrite unrotated;[|assumption]. repeat split;[exact L|exact R|exact K|now right].
Qed.
Print Assumptions restore.
