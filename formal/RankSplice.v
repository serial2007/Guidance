(* All splice positions refer to the old tree. This derivation uses the
   two splits, then the two joins, in the production evaluation order. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor Selection Rank FenceLookup
  RankProgram NativeRank TreeProgram Balance Bridge Partitions BuildTree.
Set Implicit Arguments.

Lemma path_up x y : x<=y -> pathCost x<=pathCost y.
Proof. intro H. unfold pathCost. apply le_n_S. repeat apply plus_both;assumption. Qed.
Lemma left_count k t a b : k<=nodes t ->
  order a=firstn k (order t) -> order b=skipn k (order t) ->
  nodes a=k /\ nodes b=nodes t-k.
Proof.
  intros K H J. rewrite <- !order_size in *. rewrite H,J.
  clear H J. revert k K. generalize (order t). intro xs.
  induction xs as [|x xs IH];intros [|k] L;try solve [inversion L |split;reflexivity].
  cbn [firstn skipn length]. destruct (IH k (le_S_n _ _ L)) as [A B]. now rewrite A,B.
Qed.
Definition joinCost h := S (h+S h).
Definition spliceCost h z :=
  pathCost h+pathCost h+(joinCost (Nat.max h z)+joinCost (S (Nat.max h z))).
Lemma join_bounded a b h :
  a<=h -> b<=h -> S (a + S (Nat.max a b))<=joinCost h.
Proof. intros L R. apply le_n_S,plus_both;[exact L|apply le_n_S;now apply max_up]. Qed.

Theorem splice_correct t at_ removed fresh :
  balanced t -> balanced fresh -> at_<=nodes t -> removed<=nodes t-at_ ->
  exists output deleted work,
    spliceTrees t at_ removed fresh=Some (output,deleted,work) /\
    balanced output /\ balanced deleted /\
    order output=firstn at_ (order t) ++ order fresh ++ skipn removed (skipn at_ (order t)) /\
    order deleted=firstn removed (skipn at_ (order t)) /\
    work<=spliceCost (levels t) (levels fresh).
Proof.
  intros T F A R.
  destruct (@split_work t at_ T A) as [x [y [a [P [X [Y [U [V [L [M W]]]]]]]]]].
  destruct (@left_count at_ t x y A U V) as [_ E]. rewrite <-E in R.
  destruct (@split_work y removed Y R) as [z [d [b [Q [Z [D [I [J [_ [N H]]]]]]]]]].
  destruct (joined _ _ X F) as [pre [c [G [B [O [K C]]]]]].
  destruct (joined _ _ B D) as [out [q [S1 [S2 [S3 [_ S4]]]]]].
  exists out,z,(a+b+(c+q)). unfold spliceTrees. rewrite P,Q,G,S1.
  split;[reflexivity|]. split;[exact S2|]. split;[exact Z|].
  split;[now rewrite S3,O,U,J,V,<-app_assoc|].
  split;[now rewrite I,V|].
  apply plus_both.
  - exact (plus_both W (trans H (path_up M))).
  - assert (H1:levels x<=Nat.max (levels t) (levels fresh)) by exact (trans L (max_l _ _)).
    assert (H2:levels fresh<=Nat.max (levels t) (levels fresh)) by apply max_r.
    apply plus_both.
    + exact (trans C (join_bounded H1 H2)).
    + eapply trans;[exact S4|]. apply join_bounded.
      * exact (trans K (le_n_S _ _ (max_up H1 H2))).
      * exact (le_S _ _ (trans (trans N M) (max_l _ _))).
Qed.
Print Assumptions splice_correct.

Require Import Kernel Damage.
(* A negative signed parameter maps to None. An out-of-bounds call to
   the public adapter is rejected before either unique_ptr is moved. *)
Definition rankAllowed limit t start count incoming :=
  match start,count with
  | Some a,Some n =>
    nodes t<=limit /\ a<=nodes t /\ n<=nodes t-a /\
    nodes t-n+nodes incoming<=limit
  | _,_ => False end.
Lemma capacity total a n k limit :
  Kernel.spliceable total a n k limit=true <->
  total<=limit /\ a<=total /\ n<=total-a /\ total-n+k<=limit.
Proof.
  unfold Kernel.spliceable. split.
  - intro H. repeat match goal with
      | H:(andb _ _=true) |- _ => apply Damage.andb_iff in H; destruct H
    end. repeat split;apply le_bool;auto using add_within.
  - intros [U [A [N F]]].
    assert (D:n<=total).
    { apply le_bool. eapply leb_chain;[exact (proj1 (le_bool _ _) N)|].
      pose proof (le_plus (total-a) a) as P. rewrite comm,(split_order _ _ (proj1 (le_bool _ _) A)) in P. exact P. }
    repeat match goal with |- andb _ _=true => apply Damage.andb_iff; split end; try (apply le_bool;assumption).
    + apply le_bool. exact (trans (plus_left _ k) F).
    + apply suffix_fits,le_bool,F.
Qed.
Theorem checked_update limit t start count incoming :
  balanced t -> balanced incoming ->
  match nativeSplice limit t start count incoming with
  | None => ~rankAllowed limit t start count incoming
  | Some (output,deleted,work) =>
    rankAllowed limit t start count incoming /\ balanced output /\
    work<=spliceCost (levels t) (levels incoming)
  end.
Proof.
  intros T I. destruct start as [a|],count as [n|];try solve [exact (fun x=>x)].
  unfold nativeSplice. cbn [rankAllowed].
  destruct (Kernel.spliceable _ _ _ _ _) eqn:E.
  - apply capacity in E. destruct E as [U [A [N L]]].
    destruct (@splice_correct t a n incoming T I A N) as [z [d [w [G [Z [_ [_ [_ W]]]]]]]].
    rewrite G. auto 8.
  - intro H. apply capacity in H. now rewrite H in E.
Qed.
Print Assumptions checked_update.

(* Reachability includes edits that leave the number of rows unchanged,
   replacements by arbitrary runs and rejected ranges. No hypothesis that
   the caller supplies a balanced final tree, or any tree at all. *)
Inductive Instruction :=
| SetFlag (i:nat) (eligible:bool)
| ReplaceRows (at_ removed:option nat) (base n:nat) (classify:nat->bool).
Definition rowAction limit t op :=
  match op with
  | SetFlag i b => nativeModify t i b
  | ReplaceRows a n base count f =>
    match generate f count base count with
    | None => t
    | Some incoming =>
      match nativeSplice limit t a n incoming with
      | None=>t
      | Some (output,_,_)=>output
      end
    end
  end.
Theorem single_edit limit t op :
  balanced t -> balanced (rowAction limit t op).
Proof.
  intro B. destruct op as [i b|a n base count f].
  - exact ((proj2 (proj2 (proj2 (modify_shape t b i)))) B).
  - destruct (@generated f count base count (le_n _)) as [u [H [U _]]].
    cbn [rowAction]. rewrite H.
    pose proof (checked_update limit t a n u B U) as R.
    destruct (nativeSplice _ _ _ _ _) as [[[out gone] cost]|]; [exact (proj1 (proj2 R))|assumption].
Qed.
Fixpoint editRows limit t ops :=
  match ops with
  | []=>t
  | op::rest=>editRows limit (rowAction limit t op) rest
  end.
Lemma preserved limit ops : forall t, balanced t -> balanced (editRows limit t ops).
Proof.
  induction ops as [|o rest IH];intros t T;[exact T|].
  apply IH,single_edit,T.
Qed.
Theorem indexed_calls f base count ops limit :
  exists t, generate f count base count=Some t /\ order t=stream f base count /\
    let current := editRows limit t ops in
    balanced current /\
    forall len pos flag low, nodes current<=S len ->
      exists h, floorBound h<=S (S len) /\ pulls current pos<=h /\
        visits (nativeModify current pos flag) 0 low<=four h /\
        nativeSearch (nativeModify current pos flag) 0 low =
          linear (nativeModify current pos flag) 0 low.
Proof.
  destruct (@generated f count base count (le_n _)) as [t [H [B [_ [_ W]]]]].
  exists t. split;[exact H|]. split;[exact W|]. cbn zeta.
  pose proof (preserved limit ops t B) as A. split; [exact A|].
  intros len pos flag low N. apply exact_work;assumption.
Qed.
Print Assumptions indexed_calls.
