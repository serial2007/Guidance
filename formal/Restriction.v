(* The GUI binds the two cursor endpoints before the first notification.
   Qt may include arbitrary amounts of unchanged text on either side.
   Only the receipt, never this larger interval, authorizes a write. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Native Operations Rendering StringEditor NativeEdit Selection Damage Notice.
Set Implicit Arguments.

Lemma less_false a b : Nat.leb a b=true -> Nat.ltb b a=false.
Proof. unfold Nat.ltb. revert b. induction a; intros [|b]; simpl; try discriminate; auto; exact (IHa b). Qed.
Lemma less_true a b : Nat.ltb a b=false -> Nat.leb b a=true.
Proof. unfold Nat.ltb. revert b. induction a; intros [|b]; simpl; try discriminate; auto; exact (IHa b). Qed.
Lemma cancel_end a b : a+b-b=a.
Proof. rewrite comm. apply sub_plus. Qed.
Lemma excess p n l r :
  permits (p+l) (p+l+n) p (l+n+r)=true -> l=0 /\ r=0.
Proof.
  intros H. destruct (grant_inside _ _ _ _ H) as [A [_ C]].
  assert (Z : forall a b, Nat.leb (a+b) a=true -> b=0).
  { intros a b. induction a; [destruct b; simpl; auto;discriminate|exact IHa]. }
  rewrite <-(assoc p l n),sub_plus in C. split; [exact (Z _ _ A)|].
  apply (Z (l+n)), C.
Qed.
Lemma outside_exact p n k l r :
  nativeOutside (p+l) (p+l+n) p (l+n+r) (l+k+r) = Some (l+r).
Proof.
  unfold nativeOutside.
  destruct (permits _ _ _ _) eqn:P.
  - destruct (excess _ _ _ _ P) as [-> ->]. reflexivity.
  - cbn [negb]. rewrite (not_beyond_start p l), (assoc p (l+n) r),
      (assoc p l n),not_beyond_start,sub_plus,<-(assoc l n r),cancel_middle.
    rewrite (less_false _ _ (Selection.add_right _ _ r (le_plus l k))). reflexivity.
Qed.
Lemma at_grant p l r : (if Nat.eqb (l+r) 0 then p else p+l)=p+l.
Proof. destruct l; [rewrite <-plus_n_O;now destruct r|reflexivity]. Qed.
Lemma take_inside l n r : l+n+r-(l+r)=n.
Proof. rewrite <-assoc, (comm n r), assoc,sub_plus. reflexivity. Qed.

Theorem native_selection limit p n k l r :
  Nat.leb (p+l+n+r) limit=true ->
  Nat.leb (p+l+k+r) limit=true ->
  nativeRestrict limit (Some (p+l)) (Some (p+l+n)) (Some p)
    (Some (l+n+r)) (Some (l+k+r)) =
    Some (p+l,n,k,p+l+k).
Proof.
  intros O N.
  pose proof (leb_chain _ _ _ (le_plus _ r) O) as B.
  pose proof (leb_chain _ _ _ (le_plus _ r) N) as A.
  unfold nativeRestrict. rewrite not_beyond_start, (less_false _ _ B),
    (assoc p (l+n) r), (assoc p l n), (less_false _ _ O), outside_exact.
  unfold nativeReceipt. rewrite at_grant,!take_inside.
  assert (C : spliceable (p+l+n) (p+l) n k limit=true).
  { pose proof (size_legal (p+l) n 0 k limit) as H.
    now rewrite <- !plus_n_O in H; apply H. }
  rewrite C, cancel_end. reflexivity.
Qed.

(* This is the other direction. An accepted notification, without any
   assumption on the arguments, can only change units inside the grant.
   The returned grant has exactly the adjusted length. *)
Lemma correct_at lo hi p n k outside :
  Nat.leb lo hi=true ->
  nativeOutside lo hi p n k=Some outside ->
  permits lo hi (if Nat.eqb outside 0 then p else lo) (n-outside)=true /\
  Nat.leb outside n=true /\ Nat.leb outside k=true.
Proof.
  intro L. unfold nativeOutside. destruct (permits lo hi p n) eqn:P.
  - intro H. injection H as H. subst. replace (n-0) with n by (destruct n;reflexivity).
    auto.
  - cbn [negb]. destruct (Nat.ltb lo p) eqn:A, (Nat.ltb (p+n) hi) eqn:B;
      try discriminate. apply less_true in A,B.
    destruct (Nat.ltb k (n-(hi-lo))) eqn:K; [discriminate|].
    apply less_true in K. intro H. injection H as H. subst outside.
    set (l:=lo-p). set (d:=hi-lo). set (r:=p+n-hi).
    assert (D : p+l=lo) by (unfold l;apply split_order;assumption).
    assert (J : p+l+d=hi) by (rewrite D;unfold d;apply split_order;assumption).
    assert (N : l+d+r=n).
    { assert (E : p+(l+d+r)=p+n).
      { rewrite !assoc,D. unfold d,r. rewrite (split_order _ _ L), (split_order _ _ B). reflexivity. }
      now rewrite <-(sub_plus p (l+d+r)),E,sub_plus. }
    change (permits lo hi (if Nat.eqb (n-d) 0 then p else lo) (n-(n-d))=true /\
            Nat.leb (n-d) n=true /\ Nat.leb (n-d) k=true).
    split; [|split; [|exact K]].
    + rewrite <-N,<-J,<-D, <-(assoc l d r),cancel_middle,at_grant, (assoc l d r),take_inside.
      apply grant_whole.
    + rewrite <-N, <-(assoc l d r),cancel_middle, (assoc l d r).
      apply add_right,le_plus.
Qed.

(* Deletion and insertion in separate deliveries share the same opening
   seam. No intermediary layout notification increases write authority. *)

(* Compose the two imported programs and the source writer. The selection
   and reported window are different objects. There is no input patch. *)
Definition captured limit (old view:Text) first last at_ n k :=
  match nativeExtent (Some (length old)) (Some (length view)) at_ n k with
  | None => None
  | Some (take,put) =>
    match nativeRestrict limit first last at_ (Some take) (Some put) with
    | None => None
    | Some (i,r,v,_) =>
      if spliceable (length old) i r v limit then
        let payload := selected view i v in
        if Nat.eqb (length payload) v then
          nativeCommit old (nativeReplace old (Some (0,[])) (Some i) (Some r) payload)
        else None
      else None
    end
  end.

(* Every valid software replacement fits inside its own post-edit grant,
   even at the implementation limit. No setup by the caller is needed. *)
Theorem own_notice limit size p n k :
  spliceable size p n k limit=true ->
  nativeRestrict limit (Some p) (Some (p+n)) (Some p) (Some n) (Some k)
    = Some (p,n,k,p+k).
Proof.
  unfold spliceable. intro H. apply Damage.andb_iff in H.
  destruct H as [H K]. apply Damage.andb_iff in H. destruct H as [H L].
  apply Damage.andb_iff in H. destruct H as [H R].
  apply Damage.andb_iff in H. destruct H as [H N].
  apply Damage.andb_iff in H. destruct H as [M P].
  pose proof (add_within _ _ _ P N) as A.
  pose proof (add_within _ _ _ L K) as B.
  pose proof (sub_le _ _ n A) as D. rewrite cancel_end in D.
  pose proof (native_selection limit p n k 0 0) as T.
  rewrite <- !plus_n_O in T. cbn [Nat.add] in T. apply T.
  - exact (leb_chain _ _ _ A M).
  - exact (leb_chain _ _ _ (add_right _ _ k D) B).
Qed.
