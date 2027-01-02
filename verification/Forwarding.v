(* Reduce a prefix of compiled SSA up to its first direct transfer.
   Compute the target and the source of the first actual argument.
   No choice of Qt result or contents of a C++ object is made here. *)
Require Export Emission.
Local Open Scope uint63_scope.
Definition firstSlot (s:State) v := exists tail,regs (active s)=(1,v)::tail.
Definition nextLinear pos i:option Id :=
 match opcode i,args i with
 | Op_alloca,_::[] | Op_zext,_::[] | Op_trunc,_::[]=>Some (I.add pos 1)
 | Op_qt,_::_=>Some (y i)
 | _,_=>None end.
Record Passage:=passage {entryPC:Id; sourceSlot:Id; issuePC:Id; resumePC:Id; failPC:Id}.
Fixpoint leadTo p n pos:option Passage :=
 match n with O=>None|S k=>
 match fetch p pos with
 | None=>None
 | Some i=>
   if directCall i then
    match args i with
    | a::_=>if register a then Some (passage (x i) (lo a) pos (y i) (z i)) else None
    | _=>None end
   else if I.eqb (dst i) 1 then None
   else match nextLinear pos i with
        | Some loc=>leadTo p k loc | None=>None end
 end end.
(* The state from which the instruction is executed, its actual continuation,
   and the resulting frame are all from the SAME trace. *)
Inductive occurs {D} p (P:State->Step D->State->Prop):State->list (Step D)->Prop:=
 | here s z t rest:agrees p s z->transition p s (Next t)->
    enact p s (emit z)=Next t->P s z t->occurs p P s (z::rest)
 | later s z t rest:agrees p s z->transition p s (Next t)->
    enact p s (emit z)=Next t->occurs p P t rest->occurs p P s (z::rest).

Definition forwarded {D} p route v (s:State) (_:Step D) (t:State) :=
 exists i,fetch p (pc s)=Some i /\ directCall i=true /\
 pc s=issuePC route /\ y i=resumePC route /\ z i=failPC route /\
 pc t=entryPC route /\ firstSlot t v /\ ram t=ram s /\ symbols t=symbols s /\
 stack t=continuation (active s) (dst i) (y i) (z i) (block i)::stack s /\
 arguments (symbols s) (regs (active s)) (args i) 1=Some (regs (active t)).
Definition escaping {D} p (s:State) (event:Step D) (t:State) :=
 exists i r,fetch p (pc s)=Some i /\ opcode i=Op_qt /\
  answer (emit event)=Some r /\ exceptional r=true /\
  thrownResult s i (payload r) (memory r)=Next t.

Lemma assignment s v dst_ val:
 firstSlot s v->I.eqb dst_ 1=false->
 exists rest,regs (assign (active s) dst_ val)=(1,v)::rest.
Proof.
 intros [rest E] N. cbn [assign regs]. rewrite E. cbn [bind]. rewrite N. eexists;reflexivity.
Qed.
Lemma ordinaryLinear p s i loc v r:
 firstSlot s v->I.eqb (dst i) 1=false->
 nextLinear (pc s) i=Some loc->opcode i<>Op_qt->
 dispatch p s i=r->r<>Unresolved->
 exists t,r=Next t /\ pc t=loc /\ firstSlot t v.
Proof.
 intros F N L T <- K.
 unfold nextLinear in L. destruct (opcode i) eqn:O;try discriminate;try contradiction;
 destruct (args i) as [|a [|b xs]] eqn:A;try discriminate;inversion L;subst;
 unfold dispatch in *;rewrite O,A in *;
 destruct (scalar _ _ _) as [u|];try contradiction.
 { destruct (allocate _ _ _ _) as [[h ptr]|];try contradiction.
   eexists. split;[reflexivity|]. split;[reflexivity|]. now apply assignment. }
 all:eexists;split;[reflexivity|];split;[reflexivity|];now apply assignment.
Qed.

Lemma responded s i d xs r result v:
 firstSlot s v->I.eqb (dst i) 1=false->
 respond s i d xs r=result->result<>Unresolved->
 (exceptional r=true /\ thrownResult s i (payload r) (memory r)=result) \/
 exists t,result=Next t /\ pc t=y i /\ firstSlot t v.
Proof.
 intros F N <- K.
 unfold respond in *. destruct (StorageABI.permitted _ _ _ _ _ _ _);[|contradiction]. destruct (argumentsValid s xs);[|contradiction]. destruct (effects_dec s d (memory r));[|contradiction].
 destruct (exceptional r) eqn:E.
 - destruct (flag (hi d) 1),(defined (payload r)),(fits 128 (raw (payload r)));try contradiction;now left.
 - destruct (flag (hi d) 2),(fits_dec i (payload r)),(compatible (memory r) d (payload r)),(args_dec s (memory r) (payload r) xs);
     try contradiction.
   right. unfold normalResult. destruct (I.eqb (z i) 0).
   all:eexists;split;[reflexivity|];split;[reflexivity|];now apply assignment.
Qed.
Lemma linearStep {D} p s i loc v (a:Step D) r:
 fetch p (pc s)=Some i->firstSlot s v->I.eqb (dst i) 1=false->
 nextLinear (pc s) i=Some loc->
 enact p s (emit a)=r->r<>Unresolved->
 exists t,r=Next t /\ (escaping p s a t \/ pc t=loc /\ firstSlot t v).
Proof.
 intros Q F N L E K. unfold enact in E. rewrite Q in E.
 destruct (opcode i) eqn:T; try solve [
   unfold perform in E; rewrite T in E;
   destruct (ordinaryLinear p s i loc v r F N L ltac:(congruence) E K) as [t [A B]];
   exists t;split;[assumption|now right]].
 2:{ unfold nextLinear in L. rewrite T in L. discriminate. }
 unfold perform in E. rewrite T in E.
 destruct (args i) as [|d xs] eqn:A;[congruence|].
 destruct (answer (emit a)) as [ans|] eqn:B;[|congruence].
 unfold nextLinear in L. rewrite T,A in L. inversion L;subst loc.
 destruct (responded s i d xs ans r v F N E K) as [[H X]|[t [X Y]]].
 - unfold thrownResult in X. destruct (I.eqb (z i) 0) eqn:U.
   + assert (R:forall ks h,propagate (payload ans) (symbols s) h ks<>Unresolved->
          exists t,propagate (payload ans) (symbols s) h ks=Next t).
     { induction ks as [|k tail IH];intros h W;cbn [propagate] in *;[contradiction|].
       destruct (I.eqb (unwind k) 0);[now apply IH|eexists;reflexivity]. }
     destruct (R (stack s) (memory ans) ltac:(congruence)) as [t Y].
     exists t;split;[congruence|]. left;exists i,ans. unfold thrownResult. rewrite U. auto.
   + rewrite <-X. eexists;split;[reflexivity|]. left;exists i,ans.
     unfold thrownResult;rewrite U. auto.
 - exists t;split;[assumption|now right].
Qed.

Lemma directStep {D} p s i a tail v (z_:Step D) r:
 fetch p (pc s)=Some i->firstSlot s v->directCall i=true->
 args i=a::tail->register a=true->lo a=1->
 enact p s (emit z_)=r->r<>Unresolved->
 exists t,r=Next t /\ forwarded p (passage (x i) (lo a) (pc s) (y i) (z i)) v s z_ t.
Proof.
 intros Q F C A R J E K.
 assert (M:call s i=r).
 { unfold enact in E. rewrite Q in E. unfold directCall in C.
   unfold perform,dispatch in E. destruct (opcode i);try discriminate;exact E. }
 unfold call in M. rewrite A in M. cbn [arguments] in M.
 destruct F as [regs0 F]. unfold register in R.
 assert (V:operand (symbols s) (regs (active s)) a=Some v).
 { unfold operand. rewrite R,J,F. reflexivity. }
 rewrite V in M. destruct (arguments _ _ _ _) as [ls|] eqn:L;[|congruence].
 rewrite <-M. eexists;split;[reflexivity|].
 exists i. repeat split;try assumption;try reflexivity.
 - eexists;reflexivity.
 - rewrite A. cbn [arguments]. now rewrite V,L.
Qed.
Definition delivered {D} p route v (s:State) (z:Step D) (t:State) :=
 forwarded p route v s z t \/ escaping p s z t.

Lemma reducedStep {D} p n route s v (a:Step D) r:
 leadTo p (S n) (pc s)=Some route->sourceSlot route=1->firstSlot s v->
 enact p s (emit a)=r->r<>Unresolved->
 exists t,r=Next t /\ (delivered p route v s a t \/
              leadTo p n (pc t)=Some route /\ firstSlot t v).
Proof.
 intros G J V E K. cbn [leadTo] in G.
 destruct (fetch _ _) as [i|] eqn:Q;[|discriminate].
 destruct (directCall i) eqn:C.
 - destruct (args i) as [|arg tail] eqn:A;[discriminate|].
   destruct (register arg) eqn:R;[|discriminate]. inversion G;subst route.
   destruct (directStep p s i arg tail v a r Q V C A R J E K) as [t [N W]].
   exists t. split;[exact N|left;now left].
 - destruct (I.eqb (dst i) 1) eqn:M;[discriminate|].
   destruct (nextLinear _ _) as [loc|] eqn:L;[|discriminate].
   destruct (linearStep p s i loc v a r Q V M L E K) as [t [N H]].
   exists t. split;[assumption|]. destruct H as [X|[Y Z]].
   + left;now right.
   + right. rewrite Y. auto.
Qed.
Theorem callsOrThrows {D} p n route v:
 sourceSlot route=1->forall s (xs:list (Step D)) b,
 leadTo p n (pc s)=Some route->firstSlot s v->
 synchronized p s xs b->occurs p (delivered p route v) s xs.
Proof.
 intros S_. induction n as [|n IH];intros s xs b L F A;[discriminate|].
 destruct A as [s z b J M E|s z t xs b J M E B].
 - destruct (reducedStep p n route s v z _ L S_ F E ltac:(discriminate)) as [t [N H]].
   discriminate.
 - destruct (reducedStep p n route s v z _ L S_ F E ltac:(discriminate)) as [u [N H]].
   injection N as P;subst u. destruct H as [X|[U V]].
   + exact (here _ _ _ _ _ _ J M E X).
   + eapply later;[exact J|exact M|exact E|]. exact (IH _ _ _ U V B).
Qed.

(* A void return through a structure-result ABI leaves its payload in
   the caller's object. Do not treat the top-level interpreter's return
   bit as the contents of that object. *)
Definition voidExit p site :=
 match fetch p site with
 | Some i=>match opcode i,args i with Op_ret,[]=>true | _,_=>false end
 | None=>false end.
Definition resumed (s:State) i returnedValue h :=
 state (y i) (assign (active s) (dst i) returnedValue) (stack s) h (symbols s).
Definition unframe (s:State) h:=popFrame h (S (depth s)).
Lemma returnsToCaller {D} p r v s (a:Step D) t:
 forwarded p r v s a t->failPC r=0->voidExit p (resumePC r)=true->
 exists i,fetch p (pc s)=Some i /\
 forall herePC f h ret,
 let stop:=state herePC f (stack t) h (symbols t) in
 let next:=resumed s i ret (unframe s h) in
 returnTo stop ret=Next next /\
 (forall result,transition p next result <-> returnTo next (number Z0)=result) /\
 (forall ex,propagate ex (symbols t) h (stack t)=
            propagate ex (symbols s) (unframe s h) (stack s)).
Proof.
 intros [i [F [C [A [Y [Z [P [V [H [S_ [K B]]]]]]]]]]] Fail R.
 exists i. split;[assumption|]. intros herePC f h ret.
 unfold voidExit in R.
 destruct (fetch p (resumePC r)) as [out|] eqn:L;[|discriminate].
 assert (O:opcode out=Op_ret /\ args out=[]).
 { destruct (opcode out) eqn:G;try discriminate. destruct (args out) eqn:J;try discriminate. auto. }
 destruct O as [O T]. rewrite K,S_. rewrite Fail in Z.
 cbn [returnTo depth stack active ram pc symbols unwind caller normal target].
 split.
 - unfold unframe,depth,resumed. rewrite Z. reflexivity.
 - split.
   + intro result. unfold transition. cbn [pc resumed]. rewrite Y,L.
     unfold outcomes,dispatch. rewrite O,T. split;trivial.
   + intro ex. cbn [propagate unwind]. rewrite Z. reflexivity.
Qed.

Record Wrapper:=wrapper { startPC:Id; span:nat; routeOf:Passage }.
(* Bind the first result address to the caller's actual operand. The
   observer never supplies the value to the machine. A direct call with
   no operands at a registered entry is ruled out by the channel shape. *)
Definition nonemptyChannel p pos :=
 match coordinatesAt (channels p) pos,resultOperand p pos with
 | _::_,None=>true|_,_=>false end.
Lemma formalWords {D} p t (a:Step D):
 agrees p t a->nonemptyChannel p (pc t)=true->
 vectorAt (regs (active t)) 1 (coordinatesAt (channels p) (pc t))=Some (bindings a).
Proof.
 intros [_ [_ H]]. unfold nonemptyChannel,observedArguments in *.
 destruct (coordinatesAt _ _) as [|w rest];[discriminate|].
 destruct (resultOperand _ _);[discriminate|]. exact (fun _=>H).
Qed.
Lemma fromCaller p s t i:
 fetch p (pc s)=Some i->directCall i=true->transition p s (Next t)->
 call s i=Next t.
Proof.
 intros F C T. unfold transition in T. rewrite F in T.
 unfold directCall in C. unfold outcomes,dispatch in T.
 destruct (opcode i);try discriminate;exact T.
Qed.
Lemma actualSlot {D} p s t i (a:Step D):
 call s i=Next t->agrees p t a->nonemptyChannel p (pc t)=true->
 exists arg rest v,args i=arg::rest /\
 operand (symbols s) (regs (active s)) arg=Some v /\ firstSlot t v.
Proof.
 intros H S Q. unfold call in H.
 pose proof (formalWords _ _ _ S Q) as A. unfold nonemptyChannel in Q.
 destruct (coordinatesAt _ _) as [|widths tail];[discriminate|].
 destruct (args i) as [|arg rest].
 - cbn [arguments] in H. inversion H;subst. discriminate.
 - cbn [arguments] in H.
   destruct (operand _ _ arg) as [v|] eqn:V;[|discriminate].
   destruct (arguments _ _ rest _) as [regs'|];[|discriminate].
   inversion H;subst. exists arg,rest,v. split;[reflexivity|]. split;[exact V|]. eexists;reflexivity.
Qed.
Definition accepts p w :=
 let r:=routeOf w in
 leadTo p (span w) (startPC w)=Some r /\
 sourceSlot r=1 /\ failPC r=0 /\ voidExit p (resumePC r)=true /\ nonemptyChannel p (startPC w)=true.
Definition family p ws:=forall w,member w ws->accepts p w.
Definition continues {D} p r v s (a:Step D) t :=
 escaping p s a t \/
 (forwarded p r v s a t /\
 exists i,fetch p (pc s)=Some i /\
 forall herePC f h ret,
 let stop:=state herePC f (stack t) h (symbols t) in
 let next:=resumed s i ret (unframe s h) in
 returnTo stop ret=Next next /\
 (forall result,transition p next result <-> returnTo next (number Z0)=result) /\
 (forall ex,propagate ex (symbols t) h (stack t)=
            propagate ex (symbols s) (unframe s h) (stack s))).
(* Relate every call-site operand to the actual wrapper frame, including
   the instruction's two distinct continuations. A call without a local
   landing pad unwinds through its caller. An invoke enters its own pad. *)
Definition callerFrame {D} p s i t (xs:list (Step D)):=
 arguments (symbols s) (regs (active s)) (args i) 1=Some (regs (active t)) /\
 pc t=x i /\ ram t=ram s /\ symbols t=symbols s /\
 (exists a tail,xs=a::tail /\
    vectorAt (regs (active t)) 1 (coordinatesAt (channels p) (x i))=Some (bindings a)) /\
 forall where_ f memory_ ret ex,
 let stop:=state where_ f (stack t) memory_ (symbols t) in
 let destination:=assign (active s) (dst i) ret in
 let resume:=if I.eqb (z i) 0 then destination else enter destination (block i) (y i) None in
 let released:=unframe s memory_ in
 returnTo stop ret=Next (state (y i) resume (stack s) released (symbols s)) /\
 propagate ex (symbols t) memory_ (stack t)=
   if I.eqb (z i) 0 then propagate ex (symbols s) released (stack s)
   else let loc:=I.sub (z i) 1 in
        Next (state loc (enter (active s) (block i) loc (Some ex)) (stack s) released (symbols s)).
Lemma caller_frame {D} p s i t (a:Step D) tail:
 call s i=Next t->agrees p t a->nonemptyChannel p (pc t)=true->callerFrame p s i t (a::tail).
Proof.
 unfold call. destruct (arguments _ _ _ _) as [actual|] eqn:E;[|discriminate].
 intros H S Q. pose proof (formalWords _ _ _ S Q) as Bind.
 injection H as <-. unfold callerFrame.
 rewrite E. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 split;[reflexivity|]. split;[exists a,tail;auto|].
 intros;split;reflexivity.
Qed.
Definition atCall {D} p ws s t (xs:list (Step D)) :=
 forall i w,fetch p (pc s)=Some i->directCall i=true->
 member w ws->pc t=startPC w->
 callerFrame p s i t xs /\
 exists arg rest v,args i=arg::rest /\
 operand (symbols s) (regs (active s)) arg=Some v /\
 occurs p (continues p (routeOf w) v) t xs.
Lemma strengthen {D} p (P Q:State->Step D->State->Prop) s xs:
 (forall s x t,P s x t->Q s x t)->occurs p P s xs->occurs p Q s xs.
Proof.
 intros F T. induction T;[eapply here|eapply later];eauto.
Qed.
Definition handles {D} p ws s (xs:list (Step D)):=
 forall w,member w ws->pc s=startPC w->forall v,firstSlot s v->
 occurs p (continues p (routeOf w) v) s xs.
Theorem executes {D} p ws (cert:family p ws) s (xs:list (Step D)) b:
 synchronized p s xs b->handles p ws s xs.
Proof.
 intros T w M E v V. destruct (cert _ M) as [L [A [B [C N]]]].
 rewrite <-E in L. pose proof (callsOrThrows p _ _ v A s xs b L V T) as R.
 eapply strengthen;[|exact R].
 intros state_ event_ next_ [X|X];[right|now left].
 split;[assumption|]. exact (returnsToCaller _ _ _ _ _ _ X B C).
Qed.
Lemma derivesCall {D} p ws (cert:family p ws) s t (xs:list (Step D)) b:
 transition p s (Next t)->synchronized p t xs b->atCall p ws s t xs.
Proof.
 intros T S_ i w F C M E.
 pose proof (fromCaller p s t i F C T) as J.
 destruct (cert w M) as [_ [_ [_ [_ Y]]]]. rewrite <-E in Y.
 pose proof (executes _ _ cert t xs b S_ w M E) as K.
 destruct S_ as [t x b A|t x t' xs b A].
 all:split;[now apply caller_frame|].
 all:destruct (actualSlot p s t i x J A Y) as [a [tail [v [L [P V]]]]];
   exists a,tail,v;split;[exact L|];split;[exact P|exact (K _ V)].
Qed.
(* Include every dynamic occurrence, including recursive callbacks. *)
Inductive allVisits {D} p ws:State->list (Step D)->bool->Prop:=
 | endVisit s z b:handles p ws s (z::[])->agrees p s z->transition p s (Finish b)->
    enact p s (emit z)=Finish b->allVisits p ws s (z::[]) b
 | stepVisit s z t xs b:handles p ws s (z::xs)->agrees p s z->transition p s (Next t)->
    enact p s (emit z)=Next t->atCall p ws s t xs->allVisits p ws t xs b->allVisits p ws s (z::xs) b.
Lemma actualTrace {D} p ws s (xs:list (Step D)) b:
 allVisits p ws s xs b->synchronized p s xs b.
Proof. intro H;induction H;[eapply syncDone|eapply syncNext];eauto. Qed.
Lemma everyVisit {D} p ws (cert:family p ws) s (xs:list (Step D)) b:
 synchronized p s xs b->allVisits p ws s xs b.
Proof.
 intro H. induction H.
 - apply endVisit;auto. eapply executes;[exact cert|eapply syncDone];eauto.
 - eapply stepVisit;[|eassumption|eassumption|eassumption|eapply derivesCall;[exact cert|eassumption|eassumption]|eassumption].
   eapply executes;[exact cert|eapply syncNext];eauto.
Qed.
Theorem coverageWithCalls p ws (cert:family p ws) plan abi D dec ids
  (fixed:fixedSource p plan abi D dec ids) d (e:Execution D):
 let a:=project abi e in
 let entry:=initial (entryData (receiptOf a)) in
 (exists b,allVisits p ws entry (chronology a) b) \/
 (exists i k,prefixFailure p entry (chronology a) O i /\
         member k ids /\ ~caseAt p plan abi D dec k d e).
Proof.
 cbn zeta. destruct (trace_alternative p plan abi D dec ids fixed d (project abi e))
    as [[b S_]|F];[left;exists b;now apply everyVisit|now right].
Qed.
Print Assumptions coverageWithCalls.
