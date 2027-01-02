(* A dynamic position in the instruction stream names the Qt state
   before that instruction. The state after the last event is observable,
   but there is no fabricated event beyond the recorded stream. *)
Require Export Capture.
Module Time.
Section Steps.
Context {D A:Type}.
Variable projectKey:D->A.
Variable dec:forall x y:A,{x=y}+{x<>y}.
Fixpoint worldAt (w:NativeState D) xs n {struct n}:=
 match n,xs with
 | S k,x::t=>worldAt (successor x) t k
 | _,_=>w end.
Lemma boundary w xs tail:
 worldAt w (xs++tail) (Datatypes.length xs)=terminal w xs.
Proof. revert w. induction xs;[reflexivity|intros;apply IHxs]. Qed.
Definition key w xs at_ ptr:=
 option_map projectKey (lookupQt ptr (objects (worldAt w xs at_))).
Lemma following w xs:forall n,
 match Capture.nth xs n with
 | Some ev=>worldAt w xs (S n)=successor ev
 | None=>worldAt w xs (S n)=worldAt w xs n end.
Proof.
 revert w. induction xs as [|x xs IH];intros w [|n];try reflexivity.
 exact (IH (successor x) n).
Qed.
Definition stable w xs start finish ptr (x:A):=
 forall n,start<=n->n<=finish->key w xs n ptr=Some x.
Definition change w xs start finish ptr (x:A):=
 exists n ev,start<=n /\ S n<=finish /\ Capture.nth xs n=Some ev /\
 stable w xs start n ptr x /\
 key w xs (S n) ptr<>Some x /\
 key w xs (S n) ptr=option_map projectKey (lookupQt ptr (objects (successor ev))).
Lemma previous n m:n<=S m->n=S m \/ n<=m.
Proof. inversion 1;auto. Qed.
Lemma ordered n m:n<=m->m<=n->n=m.
Proof.
 revert m. induction n as [|n IH];intros [|m] H E;try reflexivity;try inversion H;try inversion E.
 all:f_equal;apply IH;now apply le_S_n.
Qed.
Theorem first w xs start finish ptr x:
 start<=finish->key w xs start ptr=Some x->
 stable w xs start finish ptr x \/ change w xs start finish ptr x.
Proof.
 intros H P. induction H as [|stop H IH].
 - left. intros n L R. now rewrite <-(ordered _ _ L R).
 - destruct IH as [B|[n [ev [L [U T]]]]].
   2:{ right. exists n,ev. split;[exact L|]. split;[now apply le_S|exact T]. }
   destruct (option_dec dec (key w xs (S stop) ptr) (Some x)) as [E|N].
   + left. intros i G I. destruct (previous _ _ I) as [->|K];[exact E|exact (B i G K)].
   + right. pose proof (following w xs stop) as J.
     destruct (Capture.nth xs stop) as [ev|] eqn:F.
     * exists stop,ev. split;[exact H|]. split;[apply le_n|].
       split;[exact F|]. split;[exact B|]. split;[exact N|].
       unfold key. now rewrite J.
     * exfalso. apply N. unfold key. rewrite J. exact (B stop H (le_n _)).
Qed.
Definition interval w xs a b left right X Y:=
 if Nat.leb a b then
   (key w xs a right=Some X /\ change w xs a b right X) \/
     (left<>right /\ key w xs a right<>Some X)
 else
   (key w xs b left=Some Y /\ change w xs b a left Y) \/
     (left<>right /\ key w xs b left<>Some Y).
Lemma in_order n m:if Nat.leb n m then n<=m else m<=n.
Proof.
 revert m. induction n;intros [|m];cbn;try apply le_0_n;try apply le_n.
 specialize (IHn m). destruct (Nat.leb n m);now apply le_n_S.
Qed.
Lemma explain_at w xs a b left right X Y:
 key w xs a left=Some X->key w xs b right=Some Y->X<>Y->
 interval w xs a b left right X Y.
Proof.
 unfold interval. intros L R N. pose proof (in_order a b) as H.
 destruct (Nat.leb a b).
 - destruct (option_dec dec (key w xs a right) (Some X)) as [E|T].
   + left. split;[exact E|]. destruct (first _ _ _ _ _ _ H E) as [B|C];[|exact C].
     specialize (B b H (le_n _));congruence.
   + right. split;congruence.
 - destruct (option_dec dec (key w xs b left) (Some Y)) as [E|T].
   + left. split;[exact E|]. destruct (first _ _ _ _ _ _ H E) as [B|C];[|exact C].
     specialize (B a H (le_n _));congruence.
   + right. split;congruence.
Qed.
End Steps.
End Time.
