(* A resident slot is a claim about a rank in one revision. Compare the
   occupants before and after a splice without relying on blockCountChanged.
   This check must hold even at a nested synchronous read. *)
From Corelib Require Import Lists.ListDef.
Require Import Kernel EditRender Operations Rendering StringEditor NativeEdit
  Rank Balance Bridge Selection Restriction Address Lifetime SyntaxProgram.
Set Implicit Arguments.

Fixpoint occupant {A:Type} (xs:list A) i : option A :=
  match xs,i with [],_=>None | x::_,0=>Some x | _::tail,S k=>occupant tail k end.
Lemma same_head {A:Type} (xs ys zs:list A) : forall i, i<length xs ->
  occupant (xs++ys) i=occupant (xs++zs) i.
Proof.
  induction xs;intros [|i] H;try solve [reflexivity|inversion H].
  cbn [app occupant]. now apply IHxs,le_S_n.
Qed.
Lemma following {A:Type} (xs ys:list A) : forall i,length xs<=i ->
  occupant (xs++ys) i=occupant ys (i-length xs).
Proof.
  induction xs;intros [|i] H;try solve [reflexivity|inversion H].
  cbn [app occupant length Nat.sub]. now apply IHxs,le_S_n.
Qed.
Definition touched (range:nat*nat) i := contains (fst range) (snd range) i.

Lemma local_end a limit : a<=limit -> a<=successor a limit.
Proof. intro H. apply le_bool,succ_safe,le_bool. exact H. Qed.
Lemma clear_of a z i : contains a z i=false -> i<a \/ z<=i.
Proof.
  unfold contains. destruct (Nat.leb a i) eqn:H.
  - intro K. right. now apply le_bool,less_true.
  - intro. left. now apply Address.beyond.
Qed.
Theorem unchanged_slot {A:Type} bound dep (pre old fresh rest:list A) i :
  let out:=pre++fresh++rest in
  let scope:=rangeOf bound (length out) (length pre) (length old) (length fresh) dep in
  i<bound -> touched scope i=false ->
  occupant (pre++old++rest) i=occupant out i.
Proof.
  intros out scope I U. apply clear_of in U. unfold scope,rangeOf in U.
  destruct dep;cbn [fst snd] in U.
  - destruct U as [P|Z];[inversion P|exfalso;exact (no_cycle (trans I Z))].
  - destruct U as [P|Z].
    + apply same_head. eapply trans;[exact P|]. apply le_bool,pred_safe.
    + destruct (Nat.eqb _ _) eqn:H;[|exfalso;exact (no_cycle (trans I Z))].
      apply eqb_true in H.
      assert (Q:length pre+length fresh<=length out).
      { unfold out. rewrite !length_app,assoc. apply plus_left. }
      pose proof (trans (local_end Q) Z) as K.
      unfold out. rewrite !app_assoc,following,following;rewrite !length_app,?H;auto.
Qed.

Theorem change_covered {A:Type} bound dep (pre old fresh rest:list A) i :
  let out:=pre++fresh++rest in
  let scope:=rangeOf bound (length out) (length pre) (length old) (length fresh) dep in
  i<bound ->
  (dep=true \/ occupant (pre++old++rest) i<>occupant out i) ->
  forall prior, invalidate (fst scope) (snd scope) i prior Content=Content.
Proof.
  intros out scope I H prior. apply affected_not_reused.
  change (touched scope i=true). destruct (touched scope i) eqn:K;[reflexivity|].
  exfalso. destruct H as [E|D].
  - subst dep. unfold touched,scope,rangeOf in K.
    change (Nat.leb (S i) bound=false) in K. now rewrite (proj1 (le_bool _ _) I) in K.
  - exact (D (@unchanged_slot _ bound dep pre old fresh rest i I K)).
Qed.

(* Include the immediately adjacent title and underline, when present. *)
Theorem neighbours bound count pos old fresh dep i :
  pos+fresh<=count -> i<bound ->
  predecessor pos<=i -> i<successor (pos+fresh) count ->
  touched (rangeOf bound count pos old fresh dep) i=true.
Proof.
  intros _ I P N. unfold touched,rangeOf,contains. destruct dep;cbn [fst snd].
  - exact (proj1 (le_bool _ _) I).
  - rewrite (proj1 (le_bool _ _) P). destruct (Nat.eqb _ _);apply le_bool;assumption.
Qed.

(* The owner changes at counter rollover. An arbitrary number of later
   changes, including repeated delivery of old notifications, cannot
   restore the validity of a revoked request. *)
Definition accepts issued live valid :=
  Kernel.admit (ownerMatch issued live) (Nat.eqb (snd issued) (snd live)) valid.
Lemma agrees t u : accepts t u true=true <-> t=u.
Proof.
  destruct t as [a b], u as [c d]. unfold accepts,ownerMatch,Kernel.admit.
  cbn [fst snd]. split.
  - intro H. apply Damage.andb_iff in H. destruct H as [H _].
    apply Damage.andb_iff in H. destruct H as [L R]. apply eqb_true in L,R. now subst.
  - intro E. injection E as E F. now rewrite E,F,!self_equal.
Qed.
Theorem late ceiling issued n valid :
  legal ceiling issued ->
  accepts issued (publications ceiling n (advanceClock ceiling (fst issued) (snd issued))) valid=false.
Proof.
  intro H.
  assert (order:precedes issued (publications ceiling n (bump ceiling issued))).
  { induction n;[apply advances|]. exact (later IHn (advances ceiling _)). }
  change (accepts issued (publications ceiling n (bump ceiling issued)) valid=false).
  generalize (publications ceiling n (bump ceiling issued)) order. intros live P.
  destruct valid.
  - destruct (accepts issued live true) eqn:A;[|reflexivity].
    apply agrees in A. subst live. exfalso. exact (irreflexive P).
  - unfold accepts,Kernel.admit. now destruct (ownerMatch issued live), (Nat.eqb _ _).
Qed.
Print Assumptions change_covered.
Print Assumptions neighbours.
Print Assumptions late.

(* Reusing a row based only on its own identity would not be enough for
   headings. Prove equality of the entire one-row context in both
   directions, including a missing predecessor or successor. *)
Theorem unchanged_neighbour {A:Type} bound dep (pre old fresh rest:list A) i j :
  let out:=pre++fresh++rest in
  let scope:=rangeOf bound (length out) (length pre) (length old) (length fresh) dep in
  i<bound -> i<length out -> i<=S j -> j<=S i -> touched scope i=false ->
  occupant (pre++old++rest) j=occupant out j.
Proof.
  intros out scope I N P Q K. apply clear_of in K. unfold scope,rangeOf in K.
  destruct dep;cbn [fst snd] in K.
  - destruct K as [U|U];[inversion U|exfalso;exact (no_cycle (trans I U))].
  - destruct K as [U|U].
    + apply same_head. destruct (length pre) as [|a];[inversion U|].
      rewrite left_neighbour in U. exact (le_n_S _ _ (trans Q U)).
    + destruct (Nat.eqb _ _) eqn:E;[|exfalso;exact (no_cycle (trans I U))].
      apply eqb_true in E.
      assert (R:length pre+length fresh<=length out).
      { unfold out. rewrite !length_app,assoc. apply plus_left. }
      assert (D:Nat.ltb (length pre+length fresh) (length out)=true).
      { apply le_bool. exact (trans (le_n_S _ _ (trans (local_end R) U)) N). }
      rewrite right_neighbour in U by exact D.
      pose proof (le_S_n _ _ (trans U P)) as W.
      unfold out. rewrite !app_assoc,following,following;rewrite !length_app,?E;auto.
Qed.
Definition neighboursAt {A:Type} (xs:list A) i :=
  (occupant xs (predecessor i),occupant xs i,occupant xs (S i)).
Definition cached {V:Type} (pending:Work) (old fresh:V) :=
  match pending with Clean=>old | _=>fresh end.
Theorem immediate {A V:Type} bound dep (pre old fresh rest:list A) i
    (draw:option A*option A*option A->V) prior value :
  let input:=pre++old++rest in
  let out:=pre++fresh++rest in
  let scope:=rangeOf bound (length out) (length pre) (length old) (length fresh) dep in
  i<bound -> i<length out -> (prior=Clean -> value=draw (neighboursAt input i)) ->
  cached (invalidate (fst scope) (snd scope) i prior Content)
    value (draw (neighboursAt out i)) = draw (neighboursAt out i).
Proof.
  intros input out scope I N V0.
  destruct (touched scope i) eqn:E.
  - rewrite affected_not_reused by exact E. reflexivity.
  - rewrite outside_retained by exact E. destruct prior;try reflexivity.
    cbn [cached]. rewrite (V0 eq_refl). f_equal. unfold neighboursAt.
    assert (L:i<=S (predecessor i)).
    { destruct i;[apply le_0_n|]. rewrite left_neighbour. constructor. }
    assert (R:predecessor i<=S i) by (apply le_S,le_bool,pred_safe).
    pose proof (fun j=> @unchanged_neighbour A bound dep pre old fresh rest i j I N) as U.
    unfold input,out. rewrite (U _ L R E),(U i (le_S _ _ (le_n i)) (le_S _ _ (le_n i)) E).
    now rewrite (U (S i) (le_S _ _ (le_S _ _ (le_n i))) (le_n _) E).
Qed.
Print Assumptions immediate.
