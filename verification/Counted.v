(* Compute the common multiplicity of a call across all normal continuations
   of a single-entry region. Fuel bounds the analysis of its acyclic CFG,
   never the number of iterations of an execution. *)
Require Export Forwarding.
Local Open Scope uint63_scope.
Inductive Edges:=oneEdge (a:Id)|twoEdges (a b:Id).
Definition followingEdges pos i :=
 match opcode i,args i with
 | Op_qt,_::_=>Some (oneEdge (y i))
 | Op_start_life,_::[] | Op_end_life,_::[] | Op_cmp_ne,_::_::[] =>
    Some (oneEdge (I.add pos 1))
 | Op_br,[]=>Some (oneEdge (x i))
 | Op_br,_::[]=>Some (twoEdges (x i) (y i))
 | _,_=>None end.
Definition joins (a b:option nat) :=
 match a,b with Some u,Some v=>if nat_dec u v then Some u else None |_,_=>None end.
Definition hitCount pos key n:=if I.eqb pos key then S n else n.
Fixpoint tally p key halt fuel pos:option nat :=
 if I.eqb pos halt then Some O else
 match fuel with
 | O=>None
 | S n=>match fetch p pos with
   | Some i=>let visit:=tally p key halt n in
       match match followingEdges pos i with
             | None=>None
             | Some (oneEdge a)=>visit a
             | Some (twoEdges a b)=>joins (visit a) (visit b) end with
       | None=>None|Some k=>Some (hitCount pos key k) end
   | None=>None end end.

Definition goes e t :=
 match e with oneEdge a=>pc t=a |twoEdges a b=>pc t=a \/ pc t=b end.
Definition qtAbort {D} p s (ev:Step D) result :=
 exists i r,fetch p (pc s)=Some i /\ opcode i=Op_qt /\
 answer (emit ev)=Some r /\ exceptional r=true /\
 thrownResult s i (payload r) (memory r)=result.
Lemma edge_result {D} p s i e (ev:Step D) r:
 fetch p (pc s)=Some i->followingEdges (pc s) i=Some e->
 enact p s (emit ev)=r->r<>Unresolved->
 qtAbort p s ev r \/ exists t,r=Next t /\ goes e t.
Proof.
 intros F A E K. unfold enact in E. rewrite F in E. unfold perform in E.
 unfold followingEdges in A. destruct (opcode i) eqn:O;try discriminate.
 all:try solve [
   destruct (args i) as [|a [|b [|c tail]]] eqn:T;try discriminate;
   inversion A;subst e;unfold dispatch in E;rewrite O,T in E;
   repeat match type of E with
   | context [match ?x with _=>_ end]=>destruct x eqn:? in E
   | context [if ?x then _ else _]=>destruct x eqn:? in E
   end;try congruence;right;rewrite <-E;eexists;split;[reflexivity|];
   cbn [goes continueAt jump pc];auto].
 - destruct (args i) as [|d tail] eqn:T;[discriminate|].
   destruct (answer (emit ev)) as [q|] eqn:R;[|congruence].
   inversion A;subst e. unfold respond in E.
   destruct (argumentsValid s tail);[|congruence].
   destruct (effects_dec s d (memory q));[|congruence].
   destruct (exceptional q) eqn:B.
   + destruct (flag (hi d) 1),(defined (payload q)),(fits 128 (raw (payload q)));
      try congruence. left. exists i,q;auto.
   + destruct (flag (hi d) 2),(fits_dec i (payload q)),(compatible (memory q) d (payload q)),
        (args_dec s (memory q) (payload q) tail);try congruence.
     right;rewrite <-E;eexists;split;reflexivity.
 - right. unfold dispatch in E. rewrite O in E. destruct (args i) as [|a [|b tail]];try discriminate;inversion A;subst e.
   + rewrite <-E;eexists;split;reflexivity.
   + destruct (scalar _ _ _) as [v|];[|congruence]. rewrite <-E;eexists;split;[reflexivity|].
     cbn [goes jump continueAt pc]. destruct (nonzero v);auto.
Qed.

(* A real prefix. The last PC is not consumed. A throw or a divergent
   record can never certify the normal count. *)
Inductive part {D} p key halt:State->list (Step D)->nat->State->list (Step D)->Prop:=
 | endPart s events:I.eqb (pc s) halt=true->part p key halt s events O s events
 | stepPart s ev t events n last rest:I.eqb (pc s) halt=false->
   agrees p s ev->transition p s (Next t)->enact p s (emit ev)=Next t->
   part p key halt t events n last rest->
   part p key halt s (ev::events) (hitCount (pc s) key n) last rest.
Inductive aborted {D} p halt:State->list (Step D)->Prop:=
 | atThrow s ev xs r:I.eqb (pc s) halt=false->
    agrees p s ev->transition p s r->enact p s (emit ev)=r->qtAbort p s ev r->
    aborted p halt s (ev::xs)
 | preThrow s ev xs t:I.eqb (pc s) halt=false->
    agrees p s ev->transition p s (Next t)->enact p s (emit ev)=Next t->
    aborted p halt t xs->aborted p halt s (ev::xs).
Theorem tally_sound {D} p key halt fuel:
 forall s events b n,tally p key halt fuel (pc s)=Some n->
 @synchronized D p s events b->
 (exists t rest,part p key halt s events n t rest /\ synchronized p t rest b) \/
 aborted p halt s events.
Proof.
 induction fuel as [|fuel IH];intros s events b n M T;cbn [tally] in M;
 destruct (I.eqb (pc s) halt) eqn:H;try discriminate;
 try solve [inversion M;subst;left;exists s,events;split;[now constructor|exact T]].
 destruct (fetch p (pc s)) as [i|] eqn:F;[|discriminate].
 destruct (followingEdges _ _) as [edge|] eqn:A;[|discriminate].
 destruct T as [s a b G L N |s a t events b G L N W].
 - destruct (edge_result p s i edge a _ F A N ltac:(discriminate)) as [X|[u [C _]]];
    [right;eapply atThrow;eauto|discriminate].
 - destruct (edge_result p s i edge a _ F A N ltac:(discriminate)) as [X|[u [C Q]]].
   + right;eapply atThrow;eauto.
   + injection C as C;subst u.
     assert (K:exists j,tally p key halt fuel (pc t)=Some j /\ n=hitCount (pc s) key j).
     { destruct edge as [l|l r];cbn [goes] in Q.
       - destruct (tally _ _ _ _ l) eqn:Y;[|discriminate].
         inversion M;subst n;rewrite Q;eauto.
       - unfold joins in M. destruct (tally _ _ _ _ l) eqn:Y,(tally p key halt fuel r) eqn:Z;
           try discriminate.
         destruct (nat_dec _ _);[|discriminate].
         inversion M;subst. destruct Q as [Q|Q];rewrite Q;eauto. }
     destruct K as [j [B P]]. subst n.
     destruct (IH _ _ _ _ B W) as [[last [rest [U V]]]|R].
     * left;exists last,rest;split;[eapply stepPart;eauto|exact V].
     * right;eapply preThrow;eauto.
Qed.
Print Assumptions tally_sound.

(* The local result must hold at every occurrence in a synchronized
   chronology. A prefix which cannot be synchronized already has a
   constructive location in the outer frontier. *)
Definition localCount {D} p key halt start n s (xs:list (Step D)) b :=
 pc s=start->
 (exists t rest,part p key halt s xs n t rest /\ synchronized p t rest b) \/
 aborted p halt s xs.
Inductive everyCount {D} p key halt start n:State->list (Step D)->bool->Prop :=
 | lastCount s z b:localCount p key halt start n s (z::[]) b->
   agrees p s z->transition p s (Finish b)->enact p s (emit z)=Finish b->
   everyCount p key halt start n s (z::[]) b
 | moreCount s z t rest b:localCount p key halt start n s (z::rest) b->
   agrees p s z->transition p s (Next t)->enact p s (emit z)=Next t->
   everyCount p key halt start n t rest b->everyCount p key halt start n s (z::rest) b.
Lemma repeated {D} p key halt start n fuel
 (cert:tally p key halt fuel start=Some n) s (xs:list (Step D)) b:
 synchronized p s xs b->everyCount p key halt start n s xs b.
Proof.
 assert (U:forall s (xs:list (Step D)) b,synchronized p s xs b->
                    localCount p key halt start n s xs b).
 { intros s' xs' b' Y E. eapply tally_sound;[rewrite E;exact cert|exact Y]. }
 intro H. induction H.
 - apply lastCount;auto. apply U. now constructor.
 - eapply moreCount;[|eassumption|eassumption|eassumption|eassumption].
   apply U. eapply syncNext;eauto.
Qed.
Theorem coverageCount p key halt start n fuel
 (cert:tally p key halt fuel start=Some n)
 plan abi D dec ids (fixed:fixedSource p plan abi D dec ids) d (e:Execution D):
 let a:=project abi e in
 let state0:=initial (entryData (receiptOf a)) in
 (exists b,everyCount p key halt start n state0 (chronology a) b) \/
 (exists i k,prefixFailure p state0 (chronology a) O i /\
         member k ids /\ ~caseAt p plan abi D dec k d e).
Proof.
 cbn zeta. destruct (trace_alternative p plan abi D dec ids fixed d (project abi e))
    as [[b S_]|F];[left;exists b;exact (repeated _ _ _ _ _ _ cert _ _ _ S_)|now right].
Qed.
Print Assumptions coverageCount.
