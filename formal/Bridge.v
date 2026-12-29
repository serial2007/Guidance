(* Bridge descends exactly the taller spine, then repairs the path.
   Its cost is measured in calls, including the successful base case. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Rank FenceLookup RankProgram NativeRank TreeProgram Balance.
Set Implicit Arguments.
Lemma step_low a b : oneStep a b -> a<=b.
Proof. intros [E|E];subst;auto using le_S,le_n. Qed.
Lemma step_high a b : oneStep a b -> b<=S a.
Proof. intros [E|E];subst;auto using le_S,le_n. Qed.
Lemma make_step a b : a<=b -> b<=S a -> oneStep a b.
Proof.
  intros L R. inversion R;[now right|]. left. apply both_way;auto.
Qed.
Lemma max_comm a b : Nat.max a b=Nat.max b a.
Proof. revert b. induction a;intros [|b];simpl;auto. Qed.

(* An insertion grows only the affected child. Repair cannot decrease
   the height of its old parent. In the rotation case the new maximum
   has to be strictly greater than the previous maximum. *)
Lemma grow l i p r a b :
  balanced l -> balanced r -> adjacent a b ->
  oneStep a (levels l) -> oneStep b (levels r) ->
  rotation l i p r (S (Nat.max a b)) (balance l i p r).
Proof.
  intros L R D X Y.
  pose proof (step_low X) as A. pose proof (step_low Y) as B.
  pose proof (step_high X) as U. pose proof (step_high Y) as V.
  assert (P : levels l<=S (S (levels r))).
  { exact (trans U (le_n_S _ _ (trans (right_small D) (le_n_S _ _ B)))). }
  assert (Q : levels r<=S (S (levels l))).
  { exact (trans V (le_n_S _ _ (trans (left_small D) (le_n_S _ _ A)))). }
  destruct (@restore l i p r L R P Q) as [T [O G]]. split;[exact T|]. split;[exact O|].
  apply make_step.
  - assert (K : Nat.max a b<=Nat.max (levels l) (levels r)).
    { apply max_up;[exact (trans A (max_l _ _))|exact (trans B (max_r _ _))]. }
    destruct G as [E|E];rewrite E;[|now apply le_n_S].
    destruct (heavy (levels l) (levels r)) eqn:H.
    + apply further in H. apply trans with (levels l);[|apply max_l].
      change (Nat.max (S a) (S b)<=levels l).
      apply max_up;[|exact (trans (le_n_S _ _ B) (trans (le_S _ _ (le_n _)) H))].
      exact (trans (le_n_S _ _ (trans (right_small D) (le_n_S _ _ B))) H).
    + destruct (heavy (levels r) (levels l)) eqn:J.
      * apply further in J. apply trans with (levels r);[|apply max_r].
        change (Nat.max (S a) (S b)<=levels r).
        apply max_up;[exact (trans (le_n_S _ _ A) (trans (le_S _ _ (le_n _)) J))|].
        exact (trans (le_n_S _ _ (trans (left_small D) (le_n_S _ _ A))) J).
      * apply not_further in H,J.
        assert (C:adjacent (levels l) (levels r)) by now apply close_sides.
        rewrite (@unrotated l i p r C) in E. cbn [levels] in E.
        exfalso. clear -E. generalize dependent (Nat.max (levels l) (levels r)).
        intros n. induction n; [intros;discriminate|]. intros. injection E. auto.
  - eapply trans;[exact (step_high G)|]. apply le_n_S,max_up.
    + exact (trans U (le_n_S _ _ (max_l _ _))).
    + exact (trans V (le_n_S _ _ (max_r _ _))).
Qed.

Lemma shrink l i p r old :
  balanced l -> balanced r -> adjacent (levels l) old -> oneStep (levels r) old ->
  balanced (balance l i p r) /\
  order (balance l i p r)=order l++(i,p)::order r /\
  oneStep (levels (balance l i p r)) (S (Nat.max (levels l) old)).
Proof.
  intros L R D [E|E]; subst old.
  - rewrite unrotated;[|assumption]. split;[cbn [balanced];auto|]. split;[reflexivity|now left].
  - destruct D as [D|[D|D]].
    + assert (P:adjacent (levels l) (levels r)) by (right;left;assumption).
      rewrite unrotated;[|assumption]. split;[cbn [balanced];auto|]. split;[reflexivity|].
      cbn [levels]. rewrite D, max_same,(proj2 (max_step _)). now left.
    + destruct (@outer_left l i p r L R D) as [B [O H]].
      split;[assumption|]. split;[assumption|]. rewrite D,(proj2 (max_step _)).
      rewrite D in H. unfold oneStep in *. intuition.
    + injection D as D. assert (P:adjacent (levels l) (levels r)) by (now left).
      rewrite unrotated;[|assumption]. split;[cbn [balanced];auto|]. split;[reflexivity|].
      cbn [levels]. rewrite D,max_same,(proj1 (max_step _)). now right.
Qed.

Lemma step_same x : oneStep x x.
Proof. now left. Qed.
Lemma tall_spine a b c limit :
  adjacent a b -> S (S c)<=S (Nat.max a b) -> S (Nat.max a b)<=limit ->
  c<=b /\ b<=Nat.max a b /\ b<limit.
Proof.
  intros D L N. pose proof (max_r a b) as B.
  assert (T:Nat.max a b<=S b) by (apply max_up;[now apply right_small|apply le_S,le_n]).
  split;[exact (le_S_n _ _ (trans (le_S_n _ _ L) T))|].
  split;[exact B|exact (trans (le_n_S _ _ B) N)].
Qed.
Lemma larger x y : S (S y)<=x -> y<=x.
Proof. intro H. exact (trans (le_S _ _ (le_S _ _ (le_n _))) H). Qed.

(* Symmetric form of cost <= 1 + |hl - hr|, without subtraction. *)
Definition bridgeBound a b k :=
  (b<=a -> k+b<=S a) /\ (a<=b -> k+a<=S b).
Lemma no_cycle m : S m<=m -> False.
Proof. induction m;intro H; [inversion H|exact (IHm (le_S_n _ _ H))]. Qed.
Lemma height_gap a b : S (S b)<=a -> a<=b -> False.
Proof. intros H K. exact (no_cycle (trans (le_S _ _ (le_n _)) (trans H K))). Qed.

Theorem bridge_correct fuel : forall l i p r,
  balanced l -> balanced r -> levels l<fuel -> levels r<fuel ->
  exists t k, bridgeAt fuel l i p r=Some (t,k) /\
    rotation l i p r (Nat.max (levels l) (levels r)) t /\
    bridgeBound (levels l) (levels r) k.
Proof.
  induction fuel as [|fuel IH]; intros l i p r L R U V;[inversion U|].
  apply le_S_n in U,V. cbn [bridgeAt].
  destruct (heavy (levels l) (levels r)) eqn:H.
  - apply further in H. destruct l as [|a x b c]; [inversion H|].
    rewrite (max_reverse (larger H)).
    cbn [levels] in H,U|-*. destruct L as [A [C D]].
    destruct (tall_spine D H U) as [Q [J K]].
    destruct (IH c i p r C R K (trans (le_n_S _ _ Q) K)) as [t [k [B [[T [O G]] [M _]]]]].
    rewrite (max_reverse Q) in G. rewrite B.
    exists (balance a x b t),(S k). split;[reflexivity|].
    destruct (@grow a x b t _ _ A T D (step_same _) G) as [W [X Y]].
    split.
    + split;[exact W|]. split;[rewrite X,O;inorder|exact Y].
    + split;[intro;exact (le_n_S _ _ (trans (M Q) (le_n_S _ _ J)))|].
      intro E. exfalso. exact (height_gap H E).
  - destruct (heavy (levels r) (levels l)) eqn:J.
    + apply further in J. destruct r as [|a x b c];[inversion J|].
      rewrite (max_forward (larger J)).
      cbn [levels] in J,V|-*. destruct R as [A [C D]].
      pose proof (@tall_spine _ _ (levels l) fuel (flip_adj D)) as I. rewrite max_comm in I.
      destruct (I J V) as [Q [G K]].
      destruct (IH l i p a L A (trans (le_n_S _ _ Q) K) K) as [t [k [B [[T [O F]] [_ M]]]]].
      rewrite (max_forward Q) in F. rewrite B.
      exists (balance t x b c),(S k). split;[reflexivity|].
      destruct (@grow t x b c _ _ T C D F (step_same _)) as [W [X Y]].
      split.
      * split;[exact W|]. split;[rewrite X,O;inorder|exact Y].
      * split; [intro E;exfalso;exact (height_gap J E)|].
        intro. exact (le_n_S _ _ (trans (M Q) (le_n_S _ _ G))).
    + apply not_further in H,J.
      exists (Node l i p r),1. split;[reflexivity|].
      split.
      * split;[cbn [balanced];split;[assumption|]; split;[assumption|now apply close_sides]|].
        split;[reflexivity|now right].
      * split; intro E; exact (le_n_S _ _ E).
Qed.

Theorem attached l i p r :
  balanced l -> balanced r ->
  exists t k, bridge l i p r=Some (t,k) /\
    rotation l i p r (Nat.max (levels l) (levels r)) t /\
    bridgeBound (levels l) (levels r) k.
Proof.
  intros A B. apply bridge_correct;auto.
  - exact (le_n_S _ _ (max_l _ _)).
  - exact (le_n_S _ _ (max_r _ _)).
Qed.
Theorem detached t : balanced t -> t<>Leaf ->
  exists a i p k, detach t=Some (a,i,p,k) /\
    balanced a /\ order t=order a++[(i,p)] /\ oneStep (levels a) (levels t) /\ k<=levels t.
Proof.
  induction t as [|l _ i p r R]; [intros _ H;now elim H|].
  intros [A [B D]] _.
  destruct r as [|u j b v].
  - exists l,i,p,1. split;[reflexivity|]. split;[exact A|].
    split;[reflexivity|]. split; [|apply le_n_S,le_0_n].
    cbn [levels]. rewrite (max_reverse (le_0_n _)). now right.
  - destruct (R B ltac:(discriminate)) as [a [x [q [k [X [Y [O [H K]]]]]]]].
    destruct (@shrink l i p a _ A Y D H) as [C [E F]].
    exists (balance l i p a),x,q,(S k). split.
    + change ((match detach (Node u j b v) with
          | Some (h,x0,b0,k0)=>Some (balance l i p h,x0,b0,S k0)
          | None=>None end)=Some (balance l i p a,x,q,S k)).
      rewrite X. reflexivity.
    + split;[exact C|]. split.
      * rewrite E. change (order l++(i,p)::order (Node u j b v)=(order l ++ (i,p)::order a) ++ [(x,q)]).
        rewrite O. inorder.
      * split;[exact F|]. apply le_n_S. exact (trans K (max_r _ _)).
Qed.

Lemma le_choice a b : a<=b \/ b<=a.
Proof.
  revert b. induction a;intros [|b];auto using le_0_n.
  destruct (IHa b);auto using le_n_S.
Qed.
Lemma upper_bridge a b k : bridgeBound a b k -> k<=S (Nat.max a b).
Proof.
  intros [L R]. destruct (le_choice a b) as [H|H].
  - exact (trans (plus_left k a) (trans (R H) (le_n_S _ _ (max_r _ _)))).
  - exact (trans (plus_left k b) (trans (L H) (le_n_S _ _ (max_l _ _)))).
Qed.
Theorem joined a b :
  balanced a -> balanced b ->
  exists t k, joinTrees a b=Some (t,k) /\
    balanced t /\ order t=order a++order b /\
    levels t<=S (Nat.max (levels a) (levels b)) /\
    k<=S (levels a + S (Nat.max (levels a) (levels b))).
Proof.
  intros A B.
  destruct a as [|l i p r]; [exists b,1;repeat split; auto using le_S,le_n,le_n_S,le_0_n|].
  destruct b as [|u j q v].
  - exists (Node l i p r),1. split;[reflexivity|]. split;[exact A|].
    split.
    + change (order (Node l i p r)=order (Node l i p r)++[]). generalize (order (Node l i p r)). intro z.
      induction z;simpl;[reflexivity|now f_equal].
    + split;[apply le_S,max_l|apply le_n_S,le_0_n].
  - set (a:=Node l i p r) in *. set (b:=Node u j q v) in *.
    destruct (@detached a A ltac:(discriminate)) as [s [x [f [k [X [Y [O [H K]]]]]]]].
    destruct (@attached s x f b Y B) as [t [n [J [[T [U G]] M]]]].
    exists t,(S (k+n)). split.
    + unfold joinTrees. fold a b. rewrite X,J. reflexivity.
    + split;[exact T|]. split.
      * rewrite U,O,<-app_assoc. reflexivity.
      * assert (W:Nat.max (levels s) (levels b)<=Nat.max (levels a) (levels b)).
        { apply max_up; [exact (trans (step_low H) (max_l _ _))|apply max_r]. }
        split; [exact (trans (step_high G) (le_n_S _ _ W))|].
        apply le_n_S,plus_both;[exact K|exact (trans (upper_bridge M) (le_n_S _ _ W))].
Qed.
Print Assumptions bridge_correct.
Print Assumptions joined.
