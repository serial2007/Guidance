(* A normal or exceptional transfer restores exactly one of the suspended
   callers. The calculation is independent of the size of any subtrace. *)
Require Export Decision.
Module ActivationFlow.
Definition stacked s r:=match r with
 | Next u=>stack u=stack s \/ (exists k,stack u=k::stack s) \/
   (exists v,returnTo s v=r) \/
   (exists ex g mem,propagate ex g mem (stack s)=r)
 | _=>True end.
Lemma inner s i:stacked s (call s i).
Proof.
 unfold call. destruct (arguments _ _ _ _);[right;left;eexists;reflexivity|exact I].
Qed.
Lemma returning s v:stacked s (returnTo s v).
Proof.
 destruct (returnTo _ _) eqn:H;try exact I. right;right;left. now exists v.
Qed.
Lemma unwinding s e g h:stacked s (propagate e g h (stack s)).
Proof.
 destruct (propagate _ _ _ _) eqn:H;try exact I.
 right;right;right. now exists e,g,h.
Qed.
Lemma scoped_dispatch p s i:stacked s (dispatch p s i).
Proof.
 unfold dispatch,rmw,compareStep. cbv zeta.
 destruct (opcode i);
 repeat first [exact I|apply inner|apply returning|apply unwinding|
   solve [left;reflexivity]|
   match goal with
   | |-stacked _ (match ?d with _=>_ end)=>destruct d
   end].
Qed.
Lemma external s op desc xs answer:stacked s (respond s op desc xs answer).
Proof.
 unfold respond,thrownResult,normalResult.
 repeat first [exact I|apply unwinding|solve [left;reflexivity]|
   match goal with |-stacked _ (match ?d with _=>_ end)=>destruct d end].
Qed.
Lemma scoped {D} p s (ev:Event D):stacked s (enact p s ev).
Proof.
 unfold enact. destruct (fetch _ _) as [i|];[|exact I].
 unfold perform. destruct (opcode i);try apply scoped_dispatch.
 all:destruct (args i), (answer ev);try exact I;apply external.
Qed.
Definition resumed k s:=stack s=[] /\
 ((pc s=normal k /\ exists v,regs (active s)=bind (regs (caller k)) (target k) v) \/
  (I.eqb (unwind k) 0%uint63=false /\ pc s=I.sub (unwind k) 1%uint63 /\
   regs (active s)=regs (caller k))).
Definition protected k s:=(exists tail,stack s=tail++k::[]) \/ resumed k s.
Lemma raised k pre e g h t:
 propagate e g h (pre++k::[])=Next t->protected k t.
Proof.
 revert h. induction pre as [|a pre IH];intro h;cbn [app propagate].
 - destruct (I.eqb _ _) eqn:E;[discriminate|]. injection 1 as <-.
   right. split;[reflexivity|right;now split].
 - destruct (I.eqb _ _);[apply IH|]. injection 1 as <-. left;now exists pre.
Qed.
Lemma preserved {D} k s p (ev:Event D) t:
 (exists pre,stack s=pre++k::[])->enact p s ev=Next t->protected k t.
Proof.
 intros [pre K] A. pose proof (scoped p s ev) as U. rewrite A in U.
 destruct U as [R|[[a R]|[[v R]|[ex [g [h R]]]]]].
 - left;exists pre;congruence.
 - left;exists (a::pre). cbn [app]. congruence.
 - unfold returnTo in R. rewrite K in R. destruct pre as [|c pre];cbn [app] in R.
   + injection R as <-. right. split;[reflexivity|left].
     split;[reflexivity|exists v]. cbn [active]. destruct (I.eqb _ _);reflexivity.
   + injection R as <-. left. now exists pre.
 - rewrite K in R. exact (raised _ _ _ _ _ _ R).
Qed.
Lemma suspended k s:(exists pre,stack s=pre++k::[])->
 forall dest,match stack s with []=>I.eqb (pc s) dest|_=>false end=false.
Proof. intros [[|a pre] H] dest;now rewrite H. Qed.
Lemma first_resume {D} p dest k (xs:list (Event D)):forall s log u,
 (exists pre,stack s=pre++k::[])->until p dest s xs log=Some u->
 exists t rest h,resumed k t /\ until p dest t rest h=Some u.
Proof.
 induction xs as [|ev ts IH];intros s log u K A;
  cbn [until] in A;rewrite (suspended _ _ K dest) in A;try discriminate.
 destruct (enact _ _ _) as [t| |] eqn:E;try discriminate.
 destruct (preserved _ _ _ _ _ K E) as [R|R].
 - eapply IH;eassumption.
 - exists t,ts,(s::log);auto.
Qed.
Definition continuations op:=
 y op::(if I.eqb (z op) 0%uint63 then [] else I.sub (z op) 1%uint63::[]).
Definition edits s i t:=regs (active t)=regs (active s) \/
 exists w,regs (active t)=bind (regs (active s)) (dst i) w.
Definition blockExit s i dests t:=
 stack t=[] /\ member (pc t) dests /\ edits s i t.
Definition successors from i:option (list Id):=
 match opcode i with
 | Op_call|Op_invoke|Op_qt|Op_library=>Some (continuations i)
 | Op_br=>match args i with []=>Some (x i::[])|_=>None end
 | Op_resume|Op_ret=>Some []
 | Op_alloca|Op_getelementptr|Op_load|Op_store|Op_start_life|Op_end_life
 | Op_landingpad|Op_extractvalue|Op_phi|Op_insertvalue|Op_trunc|Op_zext=>
    Some (I.add from 1%uint63::[])
 | _=>None end.
Definition transport s i slots r:=
 match r with Next t=>blockExit s i slots t|_=>True end.
Lemma libraryStep s i a more r:
 stack s=[]->transport s i (continuations i) (respond s i a more r).
Proof.
 intros S. unfold respond,thrownResult,normalResult.
 repeat first [exact I|solve [unfold transport,blockExit,edits,continuations;
      cbn [pc continueAt stack active];split;[exact S|];split;[now left|right;eexists;
      destruct (I.eqb (z i) 0%uint63);reflexivity]]|
   match goal with
   | |-transport _ _ _ (match ?d with _=>_ end)=>destruct d eqn:?
   end].
 all:try (rewrite S;exact I).
 all:unfold transport,blockExit,edits,continuations;cbn [pc continueAt stack active enter regs];
     match goal with H:I.eqb (z ?op) 0%uint63=false|-_=>rewrite H end;
     split;[exact S|];split;[now right;left|now left].
Qed.
Lemma localStep p s i slots:
 stack s=[]->successors (pc s) i=Some slots->
 opcode i<>Op_call->opcode i<>Op_invoke->opcode i<>Op_qt->opcode i<>Op_library->
 transport s i slots (dispatch p s i).
Proof.
 intros S L A B C D. unfold successors in L.
 unfold dispatch. cbv zeta. destruct (opcode i);try discriminate;try contradiction;
 try (injection L as <-);
 repeat first [exact I|
   solve [unfold transport,blockExit,edits;split;[exact S|];split;[now left|];
          first [left;reflexivity|right;eexists;reflexivity]] |
   match goal with
   | |-transport _ _ _ (returnTo _ _)=>unfold returnTo;rewrite S
   | |-transport _ _ _ (propagate _ _ _ _)=>rewrite S
   | |-transport _ _ _ (match ?d with _=>_ end)=>destruct d
   end|discriminate].
 injection L as <-. split;[exact S|]. split;now left.
Qed.

Lemma step_shape {D} p s (ev:Event D) i slots:
 stack s=[]->fetch p (pc s)=Some i->successors (pc s) i=Some slots->
 transport s i slots (enact p s ev) \/
 (continuations i=slots /\ (opcode i=Op_call \/ opcode i=Op_invoke) /\ enact p s ev=call s i).
Proof.
 intros S F L. unfold enact. rewrite F. unfold perform. destruct (opcode i) eqn:K.
 all:try solve [left;apply localStep;try assumption;congruence].
 all:unfold successors in L;rewrite K in L;injection L as <-.
 all:try solve [left;destruct (args i),(answer ev);try exact I;apply libraryStep;exact S].
 all:right;split;[reflexivity|]. all:split;[auto|unfold dispatch;cbv zeta;now rewrite K].
Qed.
Lemma exit_scope {D} p dest s (ev:Event D) (xs:list (Event D)) log (u:Cursor D) i slots:
 stack s=[]->fetch p (pc s)=Some i->successors (pc s) i=Some slots->
 (match enact p s ev with
  | Next t=>until p dest t xs (s::log) | _=>None end)=Some u->
 exists t rest h,blockExit s i slots t /\ until p dest t rest h=Some u.
Proof.
 intros S F L A.
 pose proof (step_shape p s ev i slots S F L) as ordinary.
 destruct (enact p s ev) as [v| |] eqn:E;try discriminate.
 destruct ordinary as [ordinary|[<- [_ Call]]].
 { exists v,xs,(s::log);now split. }
 unfold call in Call. destruct (arguments _ _ _ _) as [r|];[|discriminate].
 injection Call as ->. rewrite S in A.
 match type of A with until _ _ ?st _ _ = _=>let H:=fresh "resumed_" in pose proof (first_resume p dest (continuation (active s) (dst i) (y i) (z i) (block i)) xs st _ _ ltac:(exists [];reflexivity) A) as H end.
 destruct resumed_ as [t [rest [h [[Q C] K]]]].
 exists t,rest,h. split;[|exact K]. cbn [normal target caller unwind] in C.
 split;[exact Q|]. destruct C as [[P T]|[Z [P T]]].
 - split;[now left|now right].
 - split;[unfold continuations;rewrite Z;now right;left|now left].
Qed.

(* Do not inline unbounded nested calls. Restore their real caller on
   either exit, then continue following the caller's own instructions.
   Running out of structural fuel fails to produce a certificate. *)
Definition Route:=(Id*list Id)%type.
Fixpoint alternatives (f:Id->option (list Route)) (dests:list Id):option (list Route):=
 match dests with
 | []=>Some []
 | head::tail=>match f head,alternatives f tail with
    | Some a,Some b=>Some (a++b)|_,_=>None end end.
Definition wrote reg (r:Route):Route:=(fst r,reg::snd r).
Fixpoint paths (p:Program) dest fuel pos:option (list Route):=
 if I.eqb pos dest then Some ((pos,[])::[]) else
 match fuel with
 | O=>None
 | S n=>match fetch p pos with
   | None=>None
   | Some i=>match successors pos i with
     | None=>None
     | Some dests=>option_map (map (wrote (dst i))) (alternatives (paths p dest n) dests)
     end end end.
Fixpoint untouched k writes:bool:=
 match writes with []=>true | w::t=>if I.eqb w k then false else untouched k t end.
Lemma choices f dests loc:forall rs,alternatives f dests=Some rs->
 member loc dests->
 exists child,f loc=Some child /\ forall r,member r child->member r rs.
Proof.
 induction dests as [|x xs IH];intros rs A M;[contradiction|].
 cbn [alternatives] in A. destruct (f x) as [here|] eqn:Head;[|discriminate].
 destruct (alternatives f xs) as [tail|] eqn:T;[|discriminate].
 injection A as <-. destruct M as [->|M].
 - exists here. split;[assumption|]. intros r L. apply union;now left.
 - destruct (IH tail eq_refl M) as [l [F V]].
   exists l. split;[exact F|]. intros r L. apply union;right;auto.
Qed.
Lemma image_map {A B} (f:A->B) h t:member h t->member (f h) (map f t).
Proof. induction t;[intros []|]. intros [->|W];[now left|right;auto]. Qed.
Definition preserves s u writes:=forall k,untouched k writes=true->
 lookup (regs (active u)) k=lookup (regs (active s)) k.
Theorem traversed {D} p dest fuel:forall rs s (xs:list (Event D)) log u,
 stack s=[]->paths p dest fuel (pc s)=Some rs->
 until p dest s xs log=Some u->
 stack (now u)=[] /\
 exists writes,member (pc (now u),writes) rs /\ preserves s (now u) writes.
Proof.
 induction fuel as [|n IH];intros rs s xs log u S_ P A.
 all:destruct xs as [|ev xs];cbn [until] in A;rewrite S_ in A;cbn [paths] in P;
     destruct (I.eqb (pc s) dest) eqn:E;try discriminate;
     try solve [injection P as <-;injection A as <-;split;[exact S_|];exists [];
       split;[now left|intros k K;reflexivity]].
 destruct (fetch p (pc s)) as [i|] eqn:F;[|discriminate].
 destruct (successors _ _) as [slots|] eqn:L;[|discriminate].
 destruct (alternatives _ _) as [rs'|] eqn:C;[|discriminate].
 injection P as <-.
 destruct (exit_scope p dest s ev xs log u i slots S_ F L A)
   as [t [rest [h [[G [M K]] U]]]].
 destruct (choices _ _ _ _ C M) as [zs [J V]].
 destruct (IH _ _ _ _ _ G J U) as [B [writes [W X]]].
 split;[exact B|]. exists (dst i::writes).
 split;[exact (image_map (wrote (dst i)) _ _ (V _ W))|].
 intros k R. cbn [untouched] in R. destruct (I.eqb (dst i) k) eqn:N;[discriminate|].
 rewrite (X _ R). destruct K as [H|[val H]];rewrite H;[reflexivity|].
 cbn [bind lookup]. now rewrite N.
Qed.
Definition region p fuel from dest slots:=
 exists writes,paths p dest fuel from=Some ((dest,writes)::[]) /\
   forall k,member k slots->untouched k writes=true.
Definition carried s t keys:=forall k,member k keys->
  lookup (regs (active t)) k=lookup (regs (active s)) k.
Lemma passage {D} p fuel from dest slots (c u:Cursor D):
 region p fuel from dest slots->
 stack (now c)=[]->pc (now c)=from->
 segment p dest c=Some u->
 stack (now u)=[] /\ pc (now u)=dest /\ carried (now c) (now u) slots.
Proof.
 intros [writes [P N]] S_ <- T.
 destruct (traversed _ _ _ _ _ _ _ _ S_ P T) as [G [rs [[E|E] V]]];[|contradiction].
 injection E as A B. subst rs. split;[exact G|]. split;[exact A|].
 intros k M. exact (V k (N _ M)).
Qed.
Fixpoint stages p fuel pos stops dest slots :=
 match stops with
 | []=>pos=dest
 | i::t=>region p fuel pos i slots /\ stages p fuel i t dest slots end.
Lemma stage_path {D} p fuel stops:forall pos dest slots (c u:Cursor D),
 stages p fuel pos stops dest slots->stack (now c)=[]->pc (now c)=pos->
 advance p stops c=Some u->
 stack (now u)=[] /\ pc (now u)=dest /\ carried (now c) (now u) slots.
Proof.
 induction stops as [|i t IH];intros pos dest slots c u H S E V.
 - cbn [advance] in V. injection V as <-. split;[exact S|].
   split;[exact (eq_trans E H)|intros k M;reflexivity].
 - destruct H as [R T]. cbn [advance] in V.
   destruct (segment _ _ _) as [w|] eqn:A;[|discriminate].
   destruct (passage _ _ _ _ _ _ _ R S E A) as [L [P K]].
   destruct (IH _ _ _ _ _ T L P V) as [G [Z B]].
   split;[exact G|]. split;[exact Z|].
   intros k M. exact (eq_trans (B k M) (K k M)).
Qed.
(* A receiver-preserving accessor, called at the actual compiled site.
   Observe the reply that the library contract admitted. No pointer,
   successful return or equality of documents is assumed. *)
Definition ordinaryAccess p pos slot reg next :=
 exists i,fetch p pos=Some i /\ opcode i=Op_library /\ dst i=reg /\ y i=next /\
 I.eqb (z i) 0%uint63=true /\
 exists a b,args i=a::b::arg 0%uint63 64%uint63 slot 0%uint63::[].
Definition answered {D} (c:Cursor D) v:=
 exists ev tail r,rest c=ev::tail /\ answer ev=Some r /\ exceptional r=false /\ v=payload r.
Lemma library_read {D} p pos slot reg after dest fuel (c u:Cursor D) live:
 ordinaryAccess p pos slot reg after->I.eqb pos dest=false->I.eqb reg reg=true->
 I.eqb reg live=false->region p fuel after dest (reg::live::[])->
 stack (now c)=[]->pc (now c)=pos->segment p dest c=Some u->
 stack (now u)=[] /\ pc (now u)=dest /\
 lookup (regs (active (now u))) live=lookup (regs (active (now c))) live /\
 exists v,answered c v /\ lookup (regs (active (now u))) reg=Some v.
Proof.
 intros [i [F [O [Dst [Next_ [Z [a [b A]]]]]]]] N R B C S P H.
 unfold segment in H. destruct (rest c) as [|ev tail] eqn:T;cbn [until] in H;
 rewrite S,P,N in H;[discriminate|].
 unfold enact at 1 in H. rewrite P,F in H.
 unfold perform in H. rewrite O,A in H.
 destruct (answer ev) as [r|] eqn:U;[|discriminate].
 unfold respond in H.
 repeat match type of H with
 | context[if ?f then _ else _]=>destruct f eqn:?;try discriminate
 end.
 - unfold thrownResult in H. rewrite Z,S in H. discriminate.
 - unfold normalResult in H. rewrite Z in H.
   match type of H with
   | (match continueAt ?s ?f ?pc ?mem with _=>_ end)=_=>
     let Y:=fresh "Y" in
     pose proof (passage p fuel after dest (reg::live::[])
       (cursor (state pc f (stack s) mem (symbols s)) tail (s::past c)) u C S Next_ H) as Y
   end.
   destruct Y as [Y [L K]]. split;[exact Y|]. split;[exact L|].
   split.
   + rewrite (K live (or_intror (or_introl eq_refl))).
     cbn [active now assign regs bind lookup]. now rewrite Dst,B.
   + exists (payload r). split.
     * exists ev,tail,r. now repeat split.
     * rewrite (K reg (or_introl eq_refl)).
       cbn [active now assign regs bind lookup]. now rewrite Dst,R.
Qed.

(* A cut has an input-independent clock only when each step on its way
   has exactly one local successor. Never count a nested call as a tick. *)
Fixpoint stampAt p dest fuel pos n:option (Id*nat):=
 if I.eqb pos dest then Some (pos,n) else
 match fuel with
 | O=>None
 | S k=>match fetch p pos with
   | Some i=>match opcode i with Op_call|Op_invoke=>None
     | _=>match successors pos i with Some (t::[])=>stampAt p dest k t (S n)
           |_=>None end end
   | None=>None end end.
Fixpoint stamps p fuel cuts pos n:option (Id*nat):=
 match cuts with
 | []=>Some(pos,n)
 | i::rest=>match stampAt p i fuel pos n with
   | Some (loc,tick)=>stamps p fuel rest loc tick
   | None=>None end end.
Lemma clock_tick {D} p dest fuel:forall s (xs:list (Event D)) h u pos n,
 stack s=[]->stampAt p dest fuel (pc s) (Datatypes.length h)=Some (pos,n)->
 until p dest s xs h=Some u->
 stack (now u)=[] /\ pc (now u)=pos /\ Datatypes.length (past u)=n.
Proof.
 induction fuel as [|k IH];intros s xs h u pos n Z K A;
 destruct xs as [|ev xs];cbn [until] in A;rewrite Z in A;cbn [stampAt] in K;
 destruct (I.eqb (pc s) dest) eqn:E;try discriminate;
 try solve [injection K as <- <-;injection A as <-;now repeat split].
 destruct (fetch p _) as [i|] eqn:F;[|discriminate].
 assert (B:opcode i<>Op_call /\ opcode i<>Op_invoke) by (destruct (opcode i);intuition discriminate).
 assert (U:exists next,successors (pc s) i=Some (next::[]) /\
   stampAt p dest k next (S (Datatypes.length h))=Some (pos,n)).
 { destruct (opcode i);try contradiction;try discriminate;
   match type of K with
   | context [match successors ?pc ?i with _=>_ end]=>destruct (successors pc i) as [|] eqn:J
   end;try discriminate;
   match type of K with
   | context [match ?vals with _=>_ end]=>destruct vals as [|a [|b t]]
   end;try discriminate;eexists;split;eauto. }
 destruct U as [a [R L]]. destruct (step_shape p s ev _ _ Z F R) as [V|[_ [N _]]];[|tauto].
 destruct (enact _ _ _) as [r| |] eqn:X;try discriminate.
 destruct V as [S_ [[T|T] _]];[|contradiction].
 rewrite <-T in L. exact (IH r xs (s::h) u pos n S_ L A).
Qed.
Lemma clock_ticks {D} p fuel cuts:forall (c u:Cursor D) pos n,
 stack (now c)=[]->stamps p fuel cuts (pc (now c)) (Datatypes.length (past c))=Some (pos,n)->
 advance p cuts c=Some u->
 stack (now u)=[] /\ pc (now u)=pos /\ Datatypes.length (past u)=n.
Proof.
 induction cuts as [|i t IH];intros c u pos n S K V.
 - injection K as <- <-. injection V as <-. now repeat split.
 - cbn [stamps] in K. cbn [advance] in V.
   destruct (stampAt _ _ _ _ _) as [[q k]|] eqn:F;[|discriminate].
   destruct (segment _ _ _) as [w|] eqn:J;[|discriminate].
   destruct (clock_tick _ _ _ _ _ _ _ _ _ S F J) as [A [B E]].
   rewrite <-B,<-E in K. exact (IH _ _ _ _ A K V).
Qed.
End ActivationFlow.
