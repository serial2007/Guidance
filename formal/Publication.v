From Corelib Require Import Lists.ListDef.
Require Import Kernel Operations StringEditor EditRender Native NativeEdit Gap Damage.

(* The old document remains immutable during spelling and preparation.
   Model one commit point for source, optional rich companion and pieces.
   Even a reload to equal text must invalidate the preceding ticket. *)
Record Root := root {
  spelling : string; rich : string; partition : list Text
}.
Definition consistent r := readFile (partition r) = units (spelling r).
Definition store (s cache:string) cuts := root s cache (pieces cuts (units s)).
Theorem stored_consistency s cache cuts : consistent (store s cache cuts).
Proof. unfold consistent. cbn [partition store spelling]. apply read_pieces. Qed.

Record State := published { revision:nat; currentRoot:Root }.
Definition install old ticket valid prepared next :=
  if publishable valid prepared ticket (revision old)
  then published (S (revision old)) next else old.
Theorem complete_publish old next :
  install old (revision old) true true next = published (S (revision old)) next.
Proof. unfold install,publishable. rewrite self_equal. reflexivity. Qed.
Theorem no_partial_publish old ticket valid prepared next :
  install old ticket valid prepared next = old \/
  (ticket = revision old /\ valid=true /\ prepared=true /\
   install old ticket valid prepared next = published (S (revision old)) next).
Proof.
  unfold install. destruct (publishable _ _ _ _) eqn:D; [|now left].
  apply check_revision in D. destruct D as [V [P E]]. right. auto.
Qed.
Theorem old_reply_ignored old ticket valid prepared next :
  ticket <> revision old -> install old ticket valid prepared next=old.
Proof.
  intros H. destruct (no_partial_publish old ticket valid prepared next) as [O|[E T]];
    [assumption|now exfalso].
Qed.
Theorem stamp_preserves_root old ticket valid prepared next :
  consistent (currentRoot old) -> consistent next ->
  consistent (currentRoot (install old ticket valid prepared next)).
Proof. unfold install. destruct (publishable _ _ _ _); simpl; auto. Qed.
Theorem repeated_delivery old next :
  let once:=install old (revision old) true true next in
  install once (revision old) true true next=once.
Proof.
  cbn zeta. rewrite complete_publish. apply old_reply_ignored.
  cbn [revision]. generalize (revision old). intro n.
  induction n; [discriminate|]. intro H. injection H. auto.
Qed.
Print Assumptions complete_publish.
Print Assumptions no_partial_publish.
Print Assumptions repeated_delivery.

(* Native.current / publish / commit are imported from the production
   implementation. revAfter is independent: the assembler or Qt may have
   yielded to another complete operation after the first check. *)
Lemma native_gate owner valid ticket version :
  nativePublish owner valid ticket version = true <->
  owner=true /\ valid=true /\ ticket=version.
Proof.
  unfold nativePublish,nativeCurrent,publishable.
  destruct owner,valid; simpl; try (intuition discriminate).
  split.
  - destruct (Nat.eqb ticket version) eqn:E; simpl; try discriminate.
    intro. apply eqb_true in E. auto.
  - intros [_ [_ E]]. now rewrite E,self_equal.
Qed.
Theorem final_gate earlier later valid staged ready ticket first last :
  nativeConfirm earlier later valid staged ready ticket first last = true <->
  earlier=true /\ later=true /\ valid=true /\ staged=true /\ ready=true /\
  ticket=first /\ ticket=last.
Proof.
  unfold nativeConfirm. destruct ready; [|simpl;intuition discriminate].
  cbn [negb].
  split.
  - intro K. apply native_gate in K. destruct K as [L [H Z]]. unfold nativeCurrent in H. apply andb_iff in H. destruct H as [A P].
    apply check_revision in P. intuition.
  - intros [E [L [V [S [_ [F Z]]]]]]. subst. apply native_gate. unfold nativeCurrent,publishable.
    rewrite self_equal. auto.
Qed.
Definition finishNative old liveBefore liveAfter valid staged assembled ticket first next :=
  if nativeConfirm liveBefore liveAfter valid staged assembled ticket first (revision old)
  then published (S (revision old)) next else old.
Theorem apply_current old next :
  finishNative old true true true true true (revision old) (revision old) next =
    published (S (revision old)) next.
Proof.
  unfold finishNative. rewrite (proj2 (final_gate _ _ _ _ _ _ _ _) ltac:(repeat split)).
  reflexivity.
Qed.
Theorem superseded_keeps_newer old liveBefore liveAfter valid staged assembled ticket first next :
  ticket <> revision old ->
  finishNative old liveBefore liveAfter valid staged assembled ticket first next = old.
Proof.
  intro newer. unfold finishNative.
  destruct (nativeConfirm _ _ _ _ _ _ _ _) eqn:H; [|reflexivity].
  apply final_gate in H. intuition.
Qed.
Print Assumptions final_gate.
Print Assumptions apply_current.
Print Assumptions superseded_keeps_newer.
