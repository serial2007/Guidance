(* A rank split rebuilds a path with one bridge at each level. Charging
   the full height for each bridge would give a quadratic-in-height bound.
   Charge instead the increase of its result height. These terms cancel
   between recursive levels, for arbitrary successive split positions. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations Rendering StringEditor NativeEdit Selection Restriction
  Rank FenceLookup RankProgram NativeRank TreeProgram Balance Bridge.
Set Implicit Arguments.
Fixpoint budget h := match h with 0 => 1 | S n => S (S (S (budget n))) end.
Lemma budget_up h z : h<=z -> budget h<=budget z.
Proof. intro H. induction H; [constructor|cbn [budget];auto using le_S]. Qed.
Lemma base_cost h : 1<=budget h.
Proof. exact (budget_up (le_0_n h)). Qed.
Definition charged h x y := budget h + (x+y).
Lemma charged_base h a b : 1<=charged h a b.
Proof. exact (trans (base_cost h) (plus_left _ _)). Qed.

Lemma pays a b new k : a<=S b -> bridgeBound a b k ->
  oneStep (Nat.max a b) new -> k+a<=S (S new).
Proof.
  intros A [L R] H. destruct (le_choice a b) as [P|P].
  - rewrite (max_forward P) in H.
    exact (le_S _ _ (trans (R P) (le_n_S _ _ (step_low H)))).
  - rewrite (max_reverse P) in H.
    assert (K:k+a<=S (k+b)).
    { rewrite plus_n_Sm. exact (plus_both (le_n _) A). }
    exact (trans K (le_n_S _ _ (trans (L P) (le_n_S _ _ (step_low H))))).
Qed.
Lemma swap_cost a b k : bridgeBound a b k -> bridgeBound b a k.
Proof. unfold bridgeBound. intuition. Qed.
Lemma sum_work h z x y next k w :
  h<=z -> k<=charged h x y -> w+y<=S (S next) ->
  S (k+w)<=charged (S z) x next.
Proof.
  unfold charged. cbn [budget]. intros H K W.
  pose proof (trans K (plus_both (budget_up H) (le_n _))) as G.
  apply le_n_S. eapply trans; [exact (plus_both G (le_n w))|].
  rewrite <- !assoc,(comm y w).
  pose proof (plus_both (le_n (budget z)) (plus_both (le_n x) W)) as P.
  rewrite <- !plus_n_Sm in P. exact P.
Qed.
Lemma append_count x y t : order t=order x++order y ->
  nodes t=nodes x+nodes y.
Proof. intro H. rewrite <-order_size,H,length_app,!order_size. reflexivity. Qed.
Lemma within_right l i p r k : nodes l<k -> k<=nodes (Node l i p r) ->
  k-nodes l-1<=nodes r /\ S (nodes l)+(k-nodes l-1)=k.
Proof.
  intros L R. rewrite size_step in R.
  assert (H:k-nodes l-1=k-S (nodes l)).
  { generalize (nodes l). clear. intro a. revert k.
    induction a;intros [|k];try reflexivity;exact (IHa k). }
  rewrite H. split.
  - apply le_bool. pose proof (sub_le _ _ (S (nodes l)) (proj1 (le_bool _ _) R)) as M.
    rewrite sub_plus in M. exact M.
  - apply split_order,le_bool,L.
Qed.
Definition goodSplit t k left right cost :=
  balanced left /\ balanced right /\ order t=order left++order right /\
  nodes left=k /\ levels left<=levels t /\ levels right<=levels t /\
  cost<=charged (levels t) (levels left) (levels right).

Lemma at_end t : balanced t -> goodSplit t (nodes t) t Leaf 1.
Proof.
  intro B. unfold goodSplit. split;[assumption|]. split;[constructor|].
  split.
  - change (order t=order t++[]). clear. induction (order t);simpl;[reflexivity|now f_equal].
  - split;[reflexivity|]. split;[constructor|]. split;[apply le_0_n|apply charged_base].
Qed.
Lemma at_start t : balanced t -> goodSplit t 0 Leaf t 1.
Proof.
  intro B. unfold goodSplit. split;[constructor|]. split;[assumption|].
  split;[reflexivity|]. split;[reflexivity|]. split;[apply le_0_n|].
  split;[constructor|apply charged_base].
Qed.

Theorem partitioned t : forall k,
  balanced t -> k<=nodes t ->
  exists a b cost, partitionAt t k=Some (a,b,cost) /\ goodSplit t k a b cost.
Proof.
  induction t as [|l L i p r R];intros k B K.
  - assert (E:k=0) by (apply both_way;[exact K|apply le_0_n]).
    rewrite E. exists Leaf,Leaf,1. split;[reflexivity|now apply at_start].
  - cbn [partitionAt].
    destruct (Nat.eqb k 0) eqn:Z.
    + apply eqb_true in Z. subst k. eexists. eexists. eexists. split;[reflexivity|now apply at_start].
    + destruct (Nat.leb (nodes (Node l i p r)) k) eqn:E.
      * apply le_bool in E. rewrite (both_way K E).
        eexists. eexists. eexists. split;[reflexivity|now apply at_end].
      * destruct B as [A [C D]].
        destruct (Nat.leb k (nodes l)) eqn:H.
        -- apply le_bool in H.
           destruct (L k A H) as [x [y [q [P [X [Y [O [N [U [V W]]]]]]]]]].
           destruct (@attached y i p r Y C) as [z [w [J [[T [F G]] M]]]].
           rewrite P,J. exists x,z,(S (q+w)). split;[reflexivity|].
           unfold goodSplit. split;[exact X|]. split;[exact T|].
           split;[rewrite F;cbn [order];rewrite O;inorder|].
           split;[exact N|]. cbn [levels].
           split;[exact (le_S _ _ (trans U (max_l _ _)))|].
           split.
           ++ eapply trans;[exact (step_high G)|]. apply le_n_S,max_up.
              ** exact (trans V (max_l _ _)).
              ** apply max_r.
           ++ exact (@sum_work _ _ _ _ _ _ _ (max_l _ _) W (pays (trans V (right_small D)) M G)).
        -- assert (J:nodes l<k).
           { apply le_bool. destruct (Nat.leb (S (nodes l)) k) eqn:KK;[reflexivity|].
             pose proof (less_true _ _ KK) as D0. now rewrite D0 in H. }
           destruct (@within_right l i p r k J K) as [Q EQ].
           destruct (R _ C Q) as [x [y [q [P [X [Y [O [N [U [V W]]]]]]]]]].
           destruct (@attached l i p x A X) as [z [w [B [[T [F G]] M]]]].
           rewrite P,B. exists z,y,(S (q+w)). split;[reflexivity|].
           unfold goodSplit. split;[exact T|]. split;[exact Y|].
           split;[rewrite F;cbn [order];rewrite O;inorder|].
           split.
           ++ rewrite <-order_size,F,length_app,order_size.
              cbn [length]. now rewrite order_size,N,<-plus_n_Sm.
           ++ cbn [levels]. split.
              ** eapply trans;[exact (step_high G)|]. apply le_n_S,max_up.
                 --- apply max_l.
                 --- exact (trans U (max_r _ _)).
              ** split;[exact (le_S _ _ (trans V (max_r _ _)))|].
                 unfold charged in W|-*. rewrite (comm (levels x) (levels y)) in W.
                 rewrite (comm (levels z) (levels y)).
                 rewrite (max_comm (levels l) (levels x)) in G.
                 exact (@sum_work _ _ _ _ _ _ _ (max_r _ _) W
                   (pays (trans U (left_small D)) (swap_cost M) G)).
Qed.

Lemma exact_budget h : budget h=S (h+(h+h)).
Proof.
  induction h;[reflexivity|]. cbn [budget Nat.add]. now rewrite IHh,<- !plus_n_Sm.
Qed.
Definition pathCost h := S ((h+(h+h))+(h+h)).
Theorem split_work t k :
  balanced t -> k<=nodes t ->
  exists a b q, partitionAt t k=Some (a,b,q) /\
   balanced a /\ balanced b /\
   order a=firstn k (order t) /\ order b=skipn k (order t) /\
   levels a<=levels t /\ levels b<=levels t /\ q<=pathCost (levels t).
Proof.
  intros T K. destruct (partitioned t T K) as [a [b [q [A [B [C [D [E [F [G H]]]]]]]]]].
  exists a,b,q. split;[exact A|]. split;[exact B|]. split;[exact C|].
  subst k. rewrite D,<-(order_size a).
  assert (L:forall p r:list Item, firstn (length p) (p++r)=p /\ skipn (length p) (p++r)=r).
  { clear. induction p as [|x p IH];intros r;[now split|]. destruct (IH r) as [X Y].
    cbn [length app firstn skipn]. now rewrite X,Y. }
  destruct (L (order a) (order b)) as [X Y]. rewrite X,Y.
  split;[reflexivity|]. split;[reflexivity|].
  split;[exact F|]. split;[exact G|].
  unfold charged in H. rewrite exact_budget in H.
  exact (trans H (plus_both (le_n _) (plus_both F G))).
Qed.
Print Assumptions split_work.
