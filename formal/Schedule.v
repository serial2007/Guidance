(* Legal callback semantics. A ticket refers to one immutable request.
   Repeated delivery can repeat the notice but cannot rewrite that request.
   Neither completion order nor damage rectangle size is constrained. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations Rendering.
Set Implicit Arguments.

Record Stamp := tag { ownerId : nat; sourceRev : nat; configRev : nat; layoutRev : nat }.
Definition current (s t : Stamp) :=
  admit (Nat.eqb (ownerId s) (ownerId t))
        (Nat.eqb (sourceRev s) (sourceRev t))
        (andb (Nat.eqb (configRev s) (configRev t)) (Nat.eqb (layoutRev s) (layoutRev t))).
Lemma current_exact s t : current s t = true -> s=t.
Proof.
  destruct s as [a b c d], t as [u v w x]. intro H.
  apply fresh_ticket in H. cbn in H. destruct H as [A [B P]].
  destruct (Nat.eqb c w) eqn:C; simpl in P; try discriminate.
  apply eqb_true in A,B,C,P. now subst.
Qed.
Record Notice := notice { request : Stamp; beginAt : nat; endAt : nat }.
Definition accepts s i event :=
  andb (current s (request event)) (contains (beginAt event) (endAt event) i).

(* At a fixed revision the immutable job supplies the value for that
   generation and row, not the Qt callback itself. Results of old jobs
   may differ arbitrarily. None represents an unmaterialized row. *)
Section Schedules.
Context {Value:Type}.
Variable job : Stamp -> nat -> Value.
Variable published : Stamp.
Variable i : nat.
Definition receive (old:option Value) event :=
  if accepts published i event then Some (job (request event) i) else old.
Fixpoint deliver (old:option Value) events :=
  match events with
  | [] => old
  | event::rest => deliver (receive old event) rest
  end.
Definition covers events :=
  fold_right (fun x acc => orb (accepts published i x) acc) false events.
Theorem stale old event : request event <> published -> receive old event = old.
Proof.
  intro H. unfold receive, accepts.
  destruct (current published (request event)) eqn:M; [|reflexivity].
  exfalso. apply H. symmetry. now apply current_exact.
Qed.
Theorem admission old event : receive old event =
  if accepts published i event then Some (job published i) else old.
Proof.
  unfold receive, accepts.
  destruct (current published (request event)) eqn:M; [|reflexivity].
  apply current_exact in M. now rewrite M.
Qed.
Theorem delivery old events : deliver old events =
  if covers events then Some (job published i) else old.
Proof.
  revert old. induction events as [|event rest IH]; intro old; [reflexivity|].
  cbn [deliver]. rewrite IH,admission.
  replace (covers (event :: rest)) with
    (orb (accepts published i event) (covers rest)) by reflexivity.
  now destruct (accepts published i event), (covers rest).
Qed.
Theorem duplicate old event :
  receive (receive old event) event = receive old event.
Proof. unfold receive. now destruct (accepts published i event). Qed.
Theorem order_independent a b old other :
  covers a = true -> covers b = true -> deliver old a = deliver other b.
Proof. intros A B. rewrite !delivery, A, B. reflexivity. Qed.
End Schedules.

(* Per-row equality implies equality of the whole observed frame. In
   particular earlier jobs need not be cancelled and a reply may cover
   many more rows than requested. The coverage condition is liveness,
   independent of correctness and strictly weaker than a fixed order. *)
Fixpoint nthRow {A} (xs:list A) i : option A :=
  match xs,i with [],_ => None | x::_,0 => Some x | _::ys,S k => nthRow ys k end.
Theorem reopen_after_callbacks ordinary C cuts startEditor actions stamp notices i
  (jobs:Stamp -> nat -> option (option Draw)) :
  jobs stamp i = nthRow (stableFrame boundary ordinary C startEditor actions) i ->
  covers stamp i notices = true ->
  deliver jobs stamp i None notices =
    Some (nthRow (openFrame boundary ordinary C
      (readFile (saveFile boundary ordinary cuts (body (run operation startEditor actions))))) i).
Proof.
  intros issued progress. rewrite delivery, progress, issued.
  rewrite (physical_reopen ordinary C cuts startEditor actions). reflexivity.
Qed.
Print Assumptions order_independent.
Print Assumptions reopen_after_callbacks.

(* The same decision controls publication of a finished frame, a syntax
   job and a scaled bitmap. Recheck immediately before the side effect. *)
Theorem delivery_requires_current jobOwner jobRevision rowStillLive geometry :
  Kernel.deliver jobOwner jobRevision rowStillLive geometry=true <->
  jobOwner=true /\ jobRevision=true /\ rowStillLive=true /\ geometry=true.
Proof.
  destruct jobOwner,jobRevision,rowStillLive,geometry; simpl; intuition discriminate.
Qed.
Theorem revoked_during_measurement generation liveRow geometry :
  Kernel.deliver true generation liveRow geometry=true ->
  Kernel.deliver true false liveRow geometry=false.
Proof. reflexivity. Qed.
Print Assumptions delivery_requires_current.
