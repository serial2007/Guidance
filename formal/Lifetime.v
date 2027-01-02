(* The revision field is a bounded machine word. The ownership group
   is the identity checked by weak_ptr::lock, not a reusable address.
   Its ordinal exists only in the proof, and need not fit in a word. *)
Require Import Kernel EditRender Native NativeEdit ClockProgram Rank FenceLookup Balance Bridge.
Set Implicit Arguments.
Definition Ticket := (nat*nat)%type.
Definition bump ceiling (t:Ticket) := nextTicket ceiling (fst t) (snd t).
Definition precedes (t u:Ticket) :=
  fst t < fst u \/ (fst t=fst u /\ snd t<snd u).
Definition legal ceiling (t:Ticket) := snd t<=ceiling.

Lemma advances ceiling t : precedes t (bump ceiling t).
Proof.
  destruct t as [o n]. unfold bump, nextTicket. cbn [fst snd].
  destruct (Nat.eqb n ceiling);[left;constructor|right;split;constructor].
Qed.
Lemma bounded_counter ceiling t : legal ceiling t -> legal ceiling (bump ceiling t).
Proof.
  destruct t as [owner n]. unfold legal,bump,nextTicket. cbn [snd fst]. intro H.
  destruct (Nat.eqb n ceiling) eqn:E;[apply le_0_n|].
  inversion H; [subst;now rewrite self_equal in E|now apply le_n_S].
Qed.
Lemma later t u v : precedes t u -> precedes u v -> precedes t v.
Proof.
  unfold precedes. intros [L|[A B]] [R|[X Y]].
  - left. exact (trans L (le_S_n _ _ (le_S _ _ R))).
  - left. now rewrite <-X.
  - left. now rewrite A.
  - right. split;[now rewrite A,X|exact (trans B (le_S_n _ _ (le_S _ _ Y)))].
Qed.
Fixpoint publications ceiling n (issued:Ticket) :=
  match n with
  | 0=>issued
  | S k=>bump ceiling (publications ceiling k issued)
  end.

(* Both checks in Edit::commit. Deliveries can be arbitrarily late
   before assembly and an independent number of commits can intervene
   during assembly. Equality of the document's text is irrelevant. *)
Definition ownerMatch (t u:Ticket) := Nat.eqb (fst t) (fst u).
Definition checkBoth issued before after valid staged ready :=
  nativeConfirm (ownerMatch issued before) (ownerMatch issued after)
      valid staged ready (snd issued) (snd before) (snd after).
