(* The revision field is a bounded machine word. The ownership group
   is the identity checked by weak_ptr::lock, not a reusable address.
   Its ordinal exists only in the proof, and need not fit in a word. *)
Require Import Kernel EditRender Native NativeEdit Publication ClockProgram
               Rank FenceLookup Balance Bridge.
Set Implicit Arguments.
Definition Ticket := (nat*nat)%type.
Definition bump ceiling (t:Ticket) := nextTicket ceiling (fst t) (snd t).
Definition precedes (t u:Ticket) :=
  fst t < fst u \/ (fst t=fst u /\ snd t<snd u).
Definition legal ceiling (t:Ticket) := snd t<=ceiling.
Lemma irreflexive t : ~precedes t t.
Proof. intros [E|[_ E]];exact (no_cycle E). Qed.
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
Theorem no_revival ceiling n t :
  legal ceiling t ->
  legal ceiling (publications ceiling n t) /\
  (t=publications ceiling n t <-> n=0).
Proof.
  intro H. assert (F:forall k,precedes t (publications ceiling (S k) t)).
  { intro k. induction k as [|k IH];[apply advances|].
    exact (later IH (advances ceiling _)). }
  split.
  - induction n;[exact H|now apply bounded_counter].
  - destruct n as [|n];[split;reflexivity|].
    split;[|discriminate]. intro A. specialize (F n).
    rewrite <-A in F. exfalso; exact (irreflexive F).
Qed.

(* Both checks in Edit::commit. Deliveries can be arbitrarily late
   before assembly and an independent number of commits can intervene
   during assembly. Equality of the document's text is irrelevant. *)
Definition ownerMatch (t u:Ticket) := Nat.eqb (fst t) (fst u).
Definition checkBoth issued before after valid staged ready :=
  nativeConfirm (ownerMatch issued before) (ownerMatch issued after)
      valid staged ready (snd issued) (snd before) (snd after).
Theorem exact_tickets t a b valid staged ready :
  checkBoth t a b valid staged ready=true <->
  t=a /\ t=b /\ valid=true /\ staged=true /\ ready=true.
Proof.
  unfold checkBoth,ownerMatch. split.
  - intro H. apply final_gate in H. destruct H as [A [B [V [S [R [X Y]]]]]].
    apply eqb_true in A,B. destruct t,a,b. cbn [fst snd] in A,B,X,Y.
    now subst.
  - intros [-> [<- [-> [-> ->]]]]. apply final_gate. rewrite !self_equal. repeat split.
Qed.
Theorem accepted_iff_no_commit ceiling t n m valid staged ready :
  legal ceiling t ->
  let before:=publications ceiling n t in
  let after:=publications ceiling m before in
  checkBoth t before after valid staged ready=true <->
    n=0 /\ m=0 /\ valid=true /\ staged=true /\ ready=true.
Proof.
  intro H. cbn zeta. destruct (no_revival n H) as [A B].
  split.
  - intro K. apply exact_tickets in K. destruct K as [F [G R]].
    split;[now apply B|]. split;[|assumption].
    apply (proj1 (proj2 (no_revival m A))). exact (eq_trans (eq_sym F) G).
  - intros [-> [-> [-> [-> ->]]]]. apply exact_tickets. repeat split;reflexivity.
Qed.
Print Assumptions no_revival.
Print Assumptions accepted_iff_no_commit.
