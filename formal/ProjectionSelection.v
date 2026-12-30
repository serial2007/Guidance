(* A queued projection is not another user command. Preserve the
   selection current when it is applied, with two independent anchor
   images. An unknown/invalid image cannot escape the replacement. *)
Require Import EditRender Kernel Rendering StringEditor Anchor Selection Damage Restriction NativeEdit Balance.
Set Implicit Arguments.
Definition project limit n pos a b k right local :=
  match rebased limit n pos a b k right with
  | None=>None
  | Some fallback=>
    match local with
    | None=>Some fallback
    | Some i=>if andb (andb (Nat.leb a pos) (Nat.leb pos b)) (Nat.leb i k)
              then Some (a+i) else Some fallback
    end
  end.
Theorem projected_bound limit n pos a b k right local y :
  Nat.leb n limit=true ->
  project limit n pos a b k right local=Some y ->
  Nat.leb y (n-(b-a)+k)=true.
Proof.
  intros N. unfold project. destruct (rebased _ _ _ _ _ _ _) as [next|] eqn:H;[|discriminate].
  pose proof (proj1 (@inside_final_string limit n pos a b k right next N H)) as L.
  destruct local as [i|]; [|now injection 1 as <-].
  destruct (andb _ _) eqn:G;[|now injection 1 as <-].
  intro J. injection J as J. subst y. apply andb_iff in G. destruct G as [_ K].
  unfold rebased,nativeAnchor,validReplacement in H.
  destruct (Nat.leb a b) eqn:A,(Nat.leb b n) eqn:B;cbn [andb] in H;
    try (destruct (Nat.leb pos n);discriminate).
  eapply leb_chain;[exact (add_right _ _ i (sub_right _ _ _ A B))|].
  rewrite (comm _ i),(comm _ k). now apply add_right.
Qed.

Definition both limit n a b k anchor focus x y :=
  match project limit n anchor a b k (Nat.leb anchor focus) x,
        project limit n focus a b k (Nat.leb focus anchor) y with
  | Some i,Some j=>if Nat.leb anchor focus then Some (i,upperEdge i j)
                    else Some (upperEdge j i,j)
  | _,_=>None
  end.
Theorem bounded_direction limit n a b k anchor focus x y i j :
  Nat.leb n limit=true -> both limit n a b k anchor focus x y=Some (i,j) ->
  Nat.leb i (n-(b-a)+k)=true /\ Nat.leb j (n-(b-a)+k)=true /\
  (if Nat.leb anchor focus then Nat.leb i j=true else Nat.leb j i=true).
Proof.
  intro N. unfold both.
  destruct (project _ _ anchor _ _ _ _ _) as [l|] eqn:L;[|discriminate].
  destruct (project _ _ focus _ _ _ _ _) as [r|] eqn:R;[|discriminate].
  pose proof (projected_bound _ _ _ _ _ _ _ _ N L) as U.
  pose proof (projected_bound _ _ _ _ _ _ _ _ N R) as V.
  destruct (Nat.leb anchor focus);intro H;inversion H;subst;
    repeat split;auto using greater_in,upper_keeps.
Qed.
Theorem retained_reverse limit n a b k anchor focus x y :
  validReplacement n limit a b k=true ->
  Nat.ltb anchor focus=false -> Nat.eqb anchor focus=false ->
  Nat.leb a focus=true -> Nat.leb anchor b=true ->
  Nat.leb y x=true -> Nat.leb x k=true ->
  both limit n a b k anchor focus (Some x) (Some y)=Some (a+x,a+y).
Proof.
  intros V L D A B P Q.
  assert (R:Nat.leb focus anchor=true) by now apply Restriction.less_true.
  assert (T:Nat.leb anchor focus=false).
  { destruct (Nat.leb anchor focus) eqn:E;[|reflexivity].
    apply Balance.le_bool in E,R. now rewrite (Balance.both_way E R),NativeEdit.self_equal in D. }
  pose proof V as Z. unfold validReplacement in Z. apply andb_iff in Z.
  destruct Z as [Z _]. apply andb_iff in Z. destruct Z as [Z _].
  apply andb_iff in Z. destruct Z as [_ M].
  pose proof (leb_chain _ _ _ B M) as N.
  unfold both,project,rebased,nativeAnchor.
  rewrite N,V,(leb_chain _ _ _ R N), T, (leb_chain _ _ _ A R),B,Q,A,
          (leb_chain _ _ _ R B),(leb_chain _ _ _ P Q).
  cbn [andb]. unfold upperEdge. rewrite (comm a y),(comm a x),(add_right _ _ a P).
  reflexivity.
Qed.
Print Assumptions bounded_direction.
Print Assumptions retained_reverse.

Require Import ProjectionGuard.
(* The new selection is copied back atomically only after both endpoint
   checks. A collapsed input calls the mapping once and reuses the result.
   For a nonempty selection the two images are independent. *)
Theorem native_both limit n a b k anchor focus x y :
  (anchor=focus -> x=y) ->
  mappedSelection limit n a b k anchor focus x y =
    both limit n a b k anchor focus x y.
Proof.
  intro H. unfold mappedSelection,both,project,insideImage,rebased.
  destruct (Nat.eqb anchor focus) eqn:E.
  - apply eqb_true in E. subst focus. rewrite (H eq_refl), leb_refl.
    destruct (nativeAnchor _ _ _ _ _ _ _) as [d|]; [|reflexivity].
    assert (U:forall i,upperEdge i i=i) by (intro i;unfold upperEdge;now rewrite leb_refl).
    destruct y as [z|];[destruct (andb _ _)|];now rewrite U.
  - destruct (Nat.leb anchor focus) eqn:T.
    + assert (K:Nat.ltb anchor focus=true).
      { apply le_bool in T. inversion T;[subst;now rewrite self_equal in E|].
        unfold Nat.ltb. apply le_bool. now apply le_n_S. }
      now rewrite K.
    + assert (K:Nat.ltb anchor focus=false).
      { destruct (Nat.ltb anchor focus) eqn:L;[|reflexivity].
        apply le_bool in L. assert (M:anchor<=focus) by exact (le_S_n _ _ (le_S _ _ L)).
        now rewrite (proj1 (le_bool _ _) M) in T. }
      now rewrite K.
Qed.
Theorem actual_direction limit n a b k anchor focus x y i j :
  (anchor=focus -> x=y) -> Nat.leb n limit=true ->
  mappedSelection limit n a b k anchor focus x y=Some (i,j) ->
  Nat.leb i (n-(b-a)+k)=true /\ Nat.leb j (n-(b-a)+k)=true /\
  (if Nat.leb anchor focus then Nat.leb i j=true else Nat.leb j i=true).
Proof.
  intros H N. rewrite native_both by exact H. now apply bounded_direction.
Qed.
Print Assumptions actual_direction.

Require Import CommandProgram Rank.
Theorem exact_interior base length prior at_ hit :
  innerBoundary base length prior at_=Some hit <->
  exists p q,prior=Some p /\ at_=Some q /\ p<q /\ q<length /\ hit=base+q.
Proof.
  unfold innerBoundary. destruct prior as [p|],at_ as [q|];try solve [
    split;[discriminate|intros [x [y [X [Y _]]]];congruence]].
  split.
  - destruct (andb _ _) eqn:T;[|discriminate]. injection 1 as H.
    apply andb_iff in T. destruct T as [A B]. apply le_bool in A,B.
    exists p,q. auto.
  - intros [x [y [X [Y [A [B E]]]]]]. injection X as X. injection Y as Y.
    subst x y hit. unfold Nat.ltb. now rewrite (proj1 (le_bool _ _) A),(proj1 (le_bool _ _) B).
Qed.
Theorem owner_bound base length prior at_ hit :
  innerBoundary base length prior at_=Some hit -> base<hit /\ hit<base+length.
Proof.
  intro H. apply exact_interior in H.
  destruct H as [p [q [_ [_ [L [R E]]]]]]. subst hit. unfold lt.
  rewrite plus_n_Sm. replace (S base) with (base+1) by (now rewrite <-plus_n_Sm,<-plus_n_O).
  split;apply plus_both;auto using le_n.
  exact (trans (le_n_S _ _ (le_0_n p)) L).
Qed.
Print Assumptions owner_bound.
