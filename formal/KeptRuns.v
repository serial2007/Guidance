(* Raw-pane edits start with the exact source string and an ordered
   stream of retained occurrences. A retained occurrence is never
   inferred from a comparison of two equal-looking paragraphs. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations Rendering StringEditor NativeEdit
  Selection Restriction Rank Balance Bridge Grants GrantProgram.
Set Implicit Arguments.
Require Import Origins.
Inductive protected i : list Retained -> Prop :=
| Current a b k tail : a<=i -> i<a+k -> protected i (run a b k::tail)
| Following h tail : protected i tail -> protected i (h::tail).
Lemma ordered_after a gs : ordered a gs -> forall z, z<=a -> ordered z gs.
Proof.
  destruct gs as [|g gs];[now intros|].
  intros [L [H D]] z P. split;[exact (trans P L)|now split].
Qed.
Lemma emitted_order x y a b rest :
  x<=a -> ordered a rest -> ordered x (issueGap x y a b rest).
Proof.
  intros L T. unfold issueGap. destruct (andb _ _).
  - exact (@ordered_after a rest T x L).
  - cbn [ordered lo hi]. auto using le_n.
Qed.
Theorem assembled_order n m runs : forall x y gs,
  gaps n m x y runs=Some gs -> ordered x gs.
Proof.
  induction runs as [|[a b k] tail IH];intros x y gs.
  - cbn [gaps]. destruct (Nat.leb x n) eqn:X, (Nat.leb y m);try discriminate.
    intro H. injection H as H. subst gs. apply emitted_order;[now apply le_bool|constructor].
  - cbn [gaps]. destruct (permits x n a k) eqn:K, (permits y m b k);try discriminate.
    destruct (gaps n m (a+k) (b+k) tail) as [rest|] eqn:R;[|discriminate].
    intro H. injection H as H. subst gs. apply emitted_order.
    + apply le_bool. exact (proj1 (grant_inside _ _ _ _ K)).
    + exact (@ordered_after _ _ (IH _ _ _ R) _ (plus_left a k)).
Qed.

(* A grant never crosses a retained original unit, even when positions
   differ after earlier edits. The empty insertion seam is still legal. *)

(* Converse: every nonempty changed gap is admitted. Here nonempty
   means that something was removed OR something was inserted. *)
Inductive touchesGap : nat -> nat -> list Retained -> nat -> nat -> nat -> nat -> Prop :=
| Last x y n m : x<=n -> y<=m -> (x<>n \/ y<>m) ->
    touchesGap x y [] n m x (n-x)
| At x y a b k tail n m : (x<>a \/ y<>b) ->
    touchesGap x y (run a b k::tail) n m x (a-x)
| Next x y a b k tail n m start width :
    touchesGap (a+k) (b+k) tail n m start width ->
    touchesGap x y (run a b k::tail) n m start width.

Fixpoint corresponds n m x y runs :=
  match runs with
  | []=>x<=n /\ y<=m
  | run a b k::tail=>
     x<=a /\ y<=b /\ a+k<=n /\ b+k<=m /\ corresponds n m (a+k) (b+k) tail
  end.
Lemma in_grant x n a k : x<=a -> a+k<=n -> permits x n a k=true.
Proof.
  intros L R. apply (proj2 (granted (grant x n) a k)). exact (conj L R).
Qed.
Theorem valid_runs n m runs : forall x y, corresponds n m x y runs ->
  exists gs,gaps n m x y runs=Some gs.
Proof.
  induction runs as [|[a b k] rest IH];intros x y H.
  - destruct H as [A B]. cbn [gaps]. rewrite (proj1 (le_bool _ _) A),(proj1 (le_bool _ _) B). eexists;reflexivity.
  - destruct H as [X [Y [A [B T]]]]. destruct (IH _ _ T) as [gs E].
    cbn [gaps]. rewrite (@in_grant _ _ _ _ X A), (@in_grant _ _ _ _ Y B), E. eexists;reflexivity.
Qed.

Require Import IndexedRows NativeEdit.

(* Actual raw assignment of a single selected interval. A vacant outside
   part corresponds to no surviving text node. *)
Definition sides a n k r :=
  (if Nat.eqb a 0 then [] else [run 0 0 a]) ++
  (if Nat.eqb r 0 then [] else [run (a+n) (a+k) r]).
Lemma within_size a n r :
  permits a (a+n+r) (a+n) r=true.
Proof.
  apply in_grant;auto using plus_left,le_n.
Qed.
Theorem gap_from_selection a n k r :
  n<>0 \/ k<>0 ->
  gaps (a+n+r) (a+k+r) 0 0 (sides a n k r)=Some [grant a (a+n)].
Proof.
  intro H.
  assert (front:forall i j a b, i<>a \/ j<>b ->
         forall gs,issueGap i j a b gs=grant i a::gs).
  { intros i j c d Z gs. unfold issueGap. destruct (andb _ _) eqn:A; [|reflexivity].
    apply Damage.andb_iff in A. destruct A as [A B]. apply eqb_true in A,B. intuition. }
  assert (D:a<>a+n \/ a<>a+k).
  { assert (Z:forall x, x<>0 -> a<>a+x).
    { intros x P T. pose proof (sub_plus a x) as R. rewrite <-T in R.
      assert (N:a-a=0) by (clear;induction a;cbn;auto). congruence. }
    destruct H;auto. }
  assert (tail:gaps (a+n+r) (a+k+r) a a
      (if Nat.eqb r 0 then [] else [run (a+n) (a+k) r])=Some [grant a (a+n)]).
  { destruct (Nat.eqb r 0) eqn:R.
    - apply eqb_true in R. subst r. rewrite <- !plus_n_O. cbn [gaps].
      rewrite !le_plus,(front _ _ _ _ D). reflexivity.
    - cbn [gaps]. rewrite !within_size, !leb_refl.
      unfold issueGap. rewrite !self_equal. cbn [andb]. fold (issueGap a a (a+n) (a+k) []).
      rewrite (front _ _ _ _ D). reflexivity. }
  unfold sides. destruct (Nat.eqb a 0) eqn:A.
  - apply eqb_true in A. subst a. exact tail.
  - cbn [app gaps].
    assert (P:forall d, permits 0 (a+d+r) 0 a=true).
    { intro d. apply in_grant;[constructor|]. cbn [Nat.add]. rewrite <-assoc. apply plus_left. }
    rewrite !P. cbn [andb Nat.add]. rewrite tail. reflexivity.
Qed.

Require Import Native.
(* Direct source call through the retained-run reader, the single-grant
   proposition, and RangeBuilder. All textual inputs are arbitrary.
   No-op candidates are permitted before examining the grant list. *)
Definition staged src basis proposed announced runs :=
  match rawGrants src basis proposed announced runs with
  | None=>None
  | Some gs=>
    if sameText src proposed then Some src else
    match gs with
    | [g] => proposeOne src proposed (lo g) (hi g)
    | _ => None end end.
Theorem raw_selection (l removed inserted r:Text) :
  let s:=l++removed++r in let result:=l++inserted++r in
  seam s (length l)=true -> seam s (length l+length removed)=true ->
  staged s s result (Some (length result))
      (sides (length l) (length removed) (length inserted) (length r))=Some result.
Proof.
  cbn zeta. intros L R. unfold staged,rawGrants.
  destruct (sameText (l++removed++r) (l++removed++r));[|contradiction].
  rewrite self_equal,!length_app,!assoc.
  destruct (sameText (l++removed++r) (l++inserted++r)) as [E|D].
  - assert (Z:forall a n k r,
       exists gs, gaps (a+n+r) (a+k+r) 0 0 (sides a n k r)=Some gs).
    { intros a n k t. apply valid_runs. unfold sides.
      assert (H:forall x y, x<=x+y+t) by (intros;rewrite <-assoc;apply plus_left).
      destruct (Nat.eqb a 0) eqn:A, (Nat.eqb t 0) eqn:T; cbn [app corresponds];
        repeat split;try apply le_0_n;try apply le_n;try apply plus_left;try apply H. }
    destruct (Z (length l) (length removed) (length inserted) (length r)) as [g G].
    now rewrite G,E.
  - assert (H:length removed<>0 \/ length inserted<>0).
    { destruct removed,inserted;try solve [contradiction|intuition discriminate]. }
    rewrite (@gap_from_selection _ _ _ _ H). apply single_positive;assumption.
Qed.

Require Import Reload.
(* Derive the two surviving fragments from arbitrary untrusted offsets
   after the bounds gate. Position, removed width and insertion length
   determine the announced length independently of candidate spelling. *)
Definition writtenSelection src a n k candidate :=
  staged src src candidate (Some (length src-n+k))
    (sides a n k (length src-(a+n))).
Theorem exact_selection src a n v :
  permits 0 (length src) a n=true ->
  seam src a=true -> seam src (a+n)=true ->
  writtenSelection src a n (length v) (splice src a n v)=Some (splice src a n v).
Proof.
  intros G L R. apply grant_inside in G. destruct G as [_ [X N]].
  pose proof (add_within _ _ _ X N) as Z.
  set (l:=firstn a src). set (d:=selected src a n). set (r:=skipn (a+n) src).
  assert (E:src=l++d++r).
  { unfold l,d,r. rewrite <-(concat_skipn src a n). symmetry. apply take_drop. }
  assert (A:length l=a) by now apply keep_length.
  assert (B:length d=n).
  { unfold d,selected. apply keep_length. now rewrite (consumed src a X). }
  assert (C:length r=length src-(a+n)) by now apply consumed.
  pose proof (raw_selection l d v r) as S.
  cbn zeta in S. rewrite <-E,A,B,C,L,R in S. specialize (S eq_refl eq_refl).
  unfold writtenSelection,splice. fold l r.
  assert (M:length src-n+length v=length (l++v++r)).
  { pose proof (f_equal (@length nat) E) as H.
    rewrite !length_app in H|-*. rewrite B in H. rewrite H,cancel_middle, <-(assoc _ _ _), (comm (length r) (length v)).
    reflexivity. }
  now rewrite M.
Qed.
