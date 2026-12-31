(* Local re-import is compared block by block. Equal display characters
   alone cannot establish equality, even for a single replacement glyph. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations Rendering Rank Balance Damage StringEditor
  NativeEdit IndexedRows Selection NotificationFrame Bridge Restriction Reload OwnerKernel OwnerPath.
Set Implicit Arguments.

Lemma equal_iff s t : equal s t=true <-> s=t.
Proof. unfold equal. destruct (sameText s t);intuition congruence. Qed.
Lemma same_block x y :
  agrees (equal (glyphs x) (glyphs y)) (equal (role x) (role y))
         (equal (inlineKey x) (inlineKey y))=true <-> x=y.
Proof.
  unfold agrees. split.
  - intro H. apply andb_iff in H as [H C]. apply andb_iff in H as [A B].
    apply equal_iff in A,B,C. destruct x,y. cbn in *. congruence.
  - intros ->. now rewrite !(proj2 (equal_iff _ _) eq_refl).
Qed.

Theorem same_owner_iff xs ys :
  sameOwner xs ys=true <-> xs=ys /\ xs<>[].
Proof.
  revert ys. induction xs as [|x xs IH];intros [|y ys];try solve [cbn;intuition congruence].
  cbn [sameOwner]. destruct (agrees _ _ _) eqn:A.
  - apply same_block in A. subst y. destruct xs as [|u us],ys as [|v vs];
      try solve [intuition congruence].
    split.
    + intro H. apply IH in H as [-> _]. split;[reflexivity|discriminate].
    + intros [E _]. apply IH. split;[congruence|discriminate].
  - split;[discriminate|]. intros [E _]. injection E as E _. subst y.
    rewrite (proj2 (same_block _ _) eq_refl) in A. discriminate.
Qed.

Theorem changed_payload before after x y :
  inlineKey x<>inlineKey y \/ role x<>role y ->
  sameOwner (before++x::after) (before++y::after)=false.
Proof.
  intro N. destruct (sameOwner _ _) eqn:H;[|reflexivity].
  apply same_owner_iff in H as [E _]. clear -E N.
  induction before;inversion E;subst;[intuition congruence|now apply IHbefore].
Qed.

Theorem grid_exact r s c d aligned pure layout a b p z stop :
  gridShape r s c d aligned pure layout a b p z stop=true <->
  r=s /\ c=d /\ aligned=true /\ (pure=true \/ layout=true) /\
  a=1 /\ b=1 /\ p=1 /\ z=stop.
Proof.
  unfold gridShape. split.
  - destruct (orb _ _) eqn:E;[discriminate|].
    intro H. apply NotificationFrame.discard in E as [E L].
    apply NotificationFrame.discard in E as [E A]. apply NotificationFrame.discard in E as [R C].
    apply NotificationFrame.kept,eqb_true in R,C. apply NotificationFrame.kept in A.
    assert (M:pure=true \/ layout=true) by (destruct pure,layout;intuition discriminate).
    destruct (orb _ _) eqn:F;[discriminate|].
    apply NotificationFrame.discard in F as [F Z]. apply NotificationFrame.discard in F as [F P].
    apply NotificationFrame.discard in F as [X Y].
    apply NotificationFrame.kept,eqb_true in X,Y,Z,P. auto 10.
  - intros [-> [-> [-> [L [-> [-> [-> ->]]]]]]]. rewrite !self_equal.
    destruct pure,layout;intuition discriminate.
Qed.

(* Declarative description of a simultaneous write. The kept pieces
   are slices of the old owner, including every seam between commands. *)
Inductive Assembly (a z:nat) (s:Text) : nat -> list Patch -> list Patch -> Text -> Prop :=
| Stop cursor pending :
    (match pending with []=>True
     | (p,n,_)::_=>z<p \/ (p=z /\ n<>0) end) ->
    Assembly a z s cursor [] pending (selected s cursor (z-cursor))
| Write cursor p n v edits pending tail :
    a<=p -> cursor<=p -> p+n<=z ->
    Assembly a z s (p+n) edits pending tail ->
    Assembly a z s cursor ((p,n,v)::edits) pending
       (selected s cursor (p-cursor)++v++tail).

Lemma edge p z n :
  orb (Nat.ltb z p) (andb (Nat.eqb p z) (negb (Nat.eqb n 0)))=true <->
  z<p \/ (p=z /\ n<>0).
Proof.
  destruct (Nat.ltb z p) eqn:L.
  - split;[intro;left;now apply le_bool|reflexivity].
  - split.
    + cbn [orb]. intro H. apply andb_iff in H as [A B]. apply eqb_true in A.
      right. split;[exact A|]. intro E. subst n. discriminate.
    + intros [K|[-> N]].
      * apply le_bool in K. unfold Nat.ltb in L. congruence.
      * rewrite self_equal. now destruct n.
Qed.

Theorem all_edits a z s changes cursor output rest :
  merge a z cursor s changes=Some (output,rest) ->
  exists applied, changes=applied++rest /\ Assembly a z s cursor applied rest output.
Proof.
  revert cursor output rest. induction changes as [|[[p n] v] changes IH];intros cursor output rest.
  - cbn [merge]. intro H. injection H as H E. subst. exists []. split;[reflexivity|constructor;exact I].
  - cbn [merge]. destruct (orb _ _) eqn:B.
    + intro H. injection H as H E. subst. exists []. split;[reflexivity|].
      apply Stop. now apply edge.
    + destruct (andb (permits a z p n) (Nat.leb cursor p)) eqn:G;[|discriminate].
      destruct (merge a z (p+n) s changes) as [[tail pending]|] eqn:R;[|discriminate].
      intro H. injection H as H E. subst output rest.
      destruct (IH _ _ _ R) as [applied [-> P]].
      exists ((p,n,v)::applied). split;[reflexivity|].
      apply andb_iff in G as [G C]. apply grant_inside in G as [A [Z N]].
      apply Write;auto;apply le_bool;auto using add_within.
Qed.

Theorem assembly_exact a z s cursor applied pending output :
  Assembly a z s cursor applied pending output ->
  merge a z cursor s (applied++pending)=Some (output,pending).
Proof.
  intro H. induction H as [cursor pending B|cursor p n v edits pending tail A L U H IH].
  - destruct pending as [|[[p n] v] rest];[reflexivity|]. cbn [app merge].
    rewrite (proj2 (edge _ _ _) B). reflexivity.
  - cbn [app merge]. assert (N:Nat.leb p z=true) by (apply le_bool;exact (trans (plus_left p n) U)).
    rewrite (Restriction.less_false _ _ N).
    assert (G:andb (Nat.eqb p z) (negb (Nat.eqb n 0))=false).
    { destruct (Nat.eqb p z) eqn:E;[|reflexivity]. apply eqb_true in E. subst p.
      destruct n;[reflexivity|]. rewrite <-plus_n_Sm in U. exfalso.
      exact (Bridge.no_cycle (trans (le_n_S _ _ (plus_left z n)) U)). }
    apply le_bool in U,A,L. unfold permits. rewrite G,A,L,N,(suffix_fits _ _ _ U),IH. reflexivity.
Qed.
Theorem untouched a z s edits pending output :
  Assembly a z s a edits pending output -> a<=z -> z<=length s ->
  exists original,
    s=firstn a s++original++skipn z s /\
    splice s a (z-a) output=firstn a s++output++skipn z s /\
    splice (splice s a (z-a) output) a (length output) original=s.
Proof.
  intros _ A Z. apply le_bool in A. apply le_bool in Z.
  exists (selected s a (z-a)).
  assert (E:firstn a s++selected s a (z-a)++skipn z s=s).
  { pose proof (concat_skipn s a (z-a)) as C. rewrite (split_order _ _ A) in C.
    rewrite <-C. apply take_drop. }
  split;[auto|]. unfold splice at 1 3. rewrite (split_order _ _ A).
  split;[reflexivity|]. pose proof (write_exact (firstn a s) output (skipn z s) (selected s a (z-a))) as H.
  rewrite (keep_length _ _ (leb_chain _ _ _ A Z)) in H. now rewrite H.
Qed.
Print Assumptions same_owner_iff.
Print Assumptions grid_exact.
Print Assumptions changed_payload.
Print Assumptions all_edits.
Print Assumptions assembly_exact.
Print Assumptions untouched.
