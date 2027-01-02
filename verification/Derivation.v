(* Eliminate the return postcondition. The generated local formulas
   contain neither evaluations nor the original postcondition as premises. *)
Require Export Contracts.
Section Calculus.
Variable p:Program.
Inductive evaluates :State->bool->Prop:=
 | returned s b:transition p s (Finish b) -> evaluates s b
 | advanced s t b:transition p s (Next t) -> evaluates t b ->evaluates s b.
(* A successful path alone is insufficient. Every admissible outcome
   must be safe, and a contradictory contract cannot prove anything. *)
Inductive wp (s:State):Prop:=
 | safe : (exists r,transition p s r)->
          (forall b,transition p s (Finish b)->b=true)->
          (~transition p s Unresolved)->
          (forall t,transition p s (Next t)->wp t)->wp s.
Definition derive := forall (X:Type) (C:X->Input) x,wp (initial (C x)).
Inductive reached:State->Prop:=
 | origin a:reached (initial a)
 | following s t:reached s->transition p s (Next t)->reached t.
Inductive path:State->State->Prop:=
 | first s t:transition p s (Next t)->path s t
 | more s u t:path s u->transition p u (Next t)->path s t.

(* The last index catches an invalid address, which cannot fetch an
   instruction. It is never interpreted as success. *)
Definition limit:=S (small (count p)).
Definition position s:=Nat.min (small (pc s)) (small (count p)).
Lemma bounded s:position s<limit.
Proof.
 unfold position,limit. apply le_n_S. generalize (small (pc s)) (small (count p)).
 intro a. induction a;intros [|n];simpl;auto using le_0_n,le_n_S.
Qed.
Local Opaque position limit.
Definition revisit i t s:=path s t /\ position t=i /\ position s=i.
(* Discharge successful comparisons and forward transfers immediately.
   Every infinite trace on finitely many positions must also have
   non-forward transfers. No syntactic cut points are supplied. *)
Definition reduce i s (r:Result):Prop:=match r with
 | Finish b=>b=true
 | Next t=>if Nat.ltb i (position t) then True else Acc (revisit i) s
 | Unresolved=>False end.
Definition demand i s (R:Result->Prop):=(exists r,R r) /\ forall r,R r->reduce i s r.
Definition local i s:=demand i s (transition p s).
Lemma rising i j:Nat.ltb i j=true->i<j.
Proof.
 unfold Nat.ltb,lt. remember (S i) as k. clear Heqk i. revert j.
 induction k as [|k IH];intros [|j] H;try apply le_0_n;try discriminate.
 apply le_n_S. exact (IH _ H).
Qed.
Definition residual i:=forall s,reached s->position s=i->local i s.
Definition conditions:=forall i,i<limit->residual i.

Lemma origin_wp:derive -> forall s,reached s->wp s.
Proof.
 intros G s H. induction H.
 - exact (G Input (fun x=>x) a).
 - destruct IHreached as [_ _ _ next]. now apply next.
Qed.
Lemma head_path s t:path s t->
 exists u,transition p s (Next u) /\ (t=u \/ path u t).
Proof.
 intro P. induction P as [s t J|s v t _ IH J].
 - exists t;auto.
 - destruct IH as [u [N [E|E]]];exists u;split;auto;right.
   + subst;now apply first.
   + eapply more;eassumption.
Qed.
Lemma descendants i s:wp s->forall t,path s t->Acc (revisit i) t.
Proof.
 intro W. induction W as [s _ _ _ _ IH]. intros t P.
 destruct (head_path _ _ P) as [u [N [D|D]]].
 - subst. constructor. intros z [J _]. exact (IH _ N _ J).
 - exact (IH _ N _ D).
Qed.
Lemma termination i s:wp s->Acc (revisit i) s.
Proof. intro W. constructor;intros t [P _]. exact (descendants i s W t P). Qed.
Lemma necessary:derive->conditions.
Proof.
 intros G i _ s P E. pose proof (origin_wp G _ P) as W.
 pose proof (termination i s W) as A. destruct W as [L F U N].
 split;[exact L|]. intros [t|b|] H;cbn [reduce].
 - destruct (Nat.ltb i (position t));auto.
 - now apply F.
 - contradiction.
Qed.
(* Remove one address at a time. Between visits to that address the
   induction hypothesis handles all remaining addresses. No trace bound,
   loop invariant, call-depth bound or success assumption enters local. *)
Lemma split_bound i n:n<=i->n=i \/ S n<=i.
Proof. intro H. induction H;[now left|right;now apply le_n_S]. Qed.
Lemma solve_prefix:conditions->forall n (P:State->Prop),
 (forall s t,P s->transition p s (Next t)->P t)->
 (forall s,P s->reached s->n<=position s->wp s)->
 forall s,P s->reached s->wp s.
Proof.
 intros L n. induction n as [|n IH];intros P closed upper.
 - intros s H R. apply upper;auto using le_0_n.
 - apply (IH P closed). intros s H R B.
   destruct (split_bound _ _ B) as [B'|B'];[|now apply upper].
   assert (K:Acc (revisit n) s).
   { constructor. intros v [D V].
     destruct (head_path _ _ D) as [t [T [E|E]]];
       destruct (Nat.ltb n (position t)) eqn:A.
     - subst v. apply termination,upper;[eapply closed|eapply following|apply rising];eassumption.
     - pose proof (proj2 (L _ (bounded s) _ R eq_refl) _ T) as Q.
       cbn [reduce] in Q. rewrite <-B',A in Q. destruct Q as [J]. apply J. now split.
     - eapply descendants;[apply upper|exact E];[eapply closed|eapply following|apply rising];eassumption.
     - pose proof (proj2 (L _ (bounded s) _ R eq_refl) _ T) as Q.
       cbn [reduce] in Q. rewrite <-B',A in Q. destruct Q as [J]. apply J. now split. }
   clear B. induction K as [s _ back].
   destruct (L _ (bounded s) _ R eq_refl) as [J Cases]. constructor.
   + exact J.
   + intros b F. exact (Cases _ F).
   + intros U. exact (Cases _ U).
   + intros t E. apply (IH (fun z=>P z /\ path s z)).
     * intros a z [A U] V. split;[eapply closed|eapply more];eassumption.
     * intros z [A U] Z D. destruct (split_bound _ _ D) as [Q|Q].
       -- apply back;auto. split;auto.
       -- now apply upper.
     * split;[eapply closed;eassumption|now apply first].
     * eapply following;eassumption.
Qed.
Theorem exact:derive <-> conditions.
Proof.
 split;[apply necessary|]. intros L X C x.
 apply (solve_prefix L limit (fun _=>True));auto using origin.
 intros s _ _ B. pose proof (bounded s) as D.
 assert (T:forall a b,a<b->b<=a->False).
 { intros a. induction a as [|a IH];intros [|b] E F;try solve [inversion E | inversion F].
   exact (IH b (le_S_n _ _ E) (le_S_n _ _ F)). }
 exact (False_rect _ (T _ _ D B)).
Qed.
Theorem counterexample a:evaluates (initial a) false ->
 exists i,i<limit /\ ~residual i.
Proof.
 assert (T:forall s b,evaluates s b->reached s->exists z,reached z /\ transition p z (Finish b)).
 { intros s b E. induction E;intro P;[now exists s|apply IHE;eapply following;eassumption]. }
 intro E. destruct (T _ _ E (origin a)) as [s [P F]].
 exists (position s). split;[apply bounded|].
 intro H. pose proof (proj2 (H _ P eq_refl) _ F) as Wrong. discriminate.
Qed.
(* Specialization substitutes the fetched instruction in the local
   formula. Only equality of machine addresses is used here. *)
Definition at_address loc:=forall s,reached s->pc s=loc->
  demand (position s) s (match fetch p loc with
  | Some op=>outcomes p s op
  | None=>fun r=>Unresolved=r end).
Lemma substitute s:transition p s=
  match fetch p (pc s) with Some op=>outcomes p s op|None=>fun r=>Unresolved=r end.
Proof.
 unfold transition. destruct (fetch p (pc s));reflexivity.
Qed.
Theorem specialize_all:derive <-> forall loc,at_address loc.
Proof.
 destruct exact as [forward backward]. split.
 - intros H loc s P <-. rewrite <-substitute. exact (forward H _ (bounded s) _ P eq_refl).
 - intro H. apply backward. intros i B s P <-. specialize (H (pc s) s P eq_refl).
   rewrite <-substitute in H. exact H.
Qed.
Theorem blocked s:reached s->
 (transition p s Unresolved \/ ~(exists r,transition p s r))->
 exists i,i<limit /\ ~residual i.
Proof.
 intros R F. exists (position s). split;[apply bounded|].
 intro H. destruct (H _ R eq_refl) as [A B].
 destruct F as [U|D];[exact (B _ U)|contradiction].
Qed.
(* Eliminate the Qt transition relation at a call. No precondition,
   returned value or success fact about the caller is assumed. *)
Theorem qt_reduction s op d xs:
 opcode op=Op_qt -> args op=d::xs ->
 (demand (position s) s (outcomes p s op) <->
    argumentsValid s xs=true /\ demand (position s) s (qtEffect s op d xs)).
Proof.
 intros K A. unfold demand,outcomes. rewrite K,A.
 destruct (argumentsValid s xs).
 - split;intuition.
 - split;[intros [_ H];exact (False_rect _ (H _ eq_refl))|intros [H _];discriminate].
Qed.
End Calculus.
Print Assumptions exact.
Print Assumptions counterexample.
