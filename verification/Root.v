(* One execution has two observations: logical display objects and their
   independent byte records. Projecting either view retains every step,
   pointer, control operand, response and actual argument. *)
Require Import Generated NativeCodec Control Counted Decision PacketVerdict.
Require IntentTrace IntentTape HistoryPublication SessionHistory ObservedSession
        Lifetime SourceMarkup OwnerSurface RowGeometry OwnerRead AuthorityTrace OwnerView TransferClosure.
Require SemanticProgram SemanticProjection StructuralProgram StructuralRoute DisplayProjection OwnerReplay OwnerPath.
Module P:=SemanticProjection.
Module Rows:=DisplayProjection.
Definition Key:Type:=StructuralProgram.Grid.
Record NativeView := view {
 nativeRows:list SemanticProgram.ObservedRow;
 nativeText:EditRender.Text;
 pure:bool;
 containers:nat;
 nativeFrames:Worklist.Forest Key;
 geometry:RowGeometry.Observation
}.
Definition Object:Type:=(NativeView*ByteString)%type.
Definition surface (u:NativeView) :=
 P.surface (nativeRows u)
   (Worklist.accepted Key Traversal.policy Traversal.callerMode Traversal.initialState
     (Worklist.flatten Key [] (nativeFrames u) []) []).
Definition wanted u:=IntentTape.image (pure u) (surface u).
Definition compiledView (u:NativeView) :=
 match Traversal.actualInputs with
 | None=>None
 | Some (m,i)=>Some (P.surface (nativeRows u)
   (Worklist.project Key Traversal.policy m i
       (Worklist.enclose (containers u) (nativeFrames u)) [])) end.
Lemma frame_refinement u:compiledView u=Some (surface u).
Proof.
 unfold compiledView,surface. rewrite Traversal.binding.
 pose (xs:=Worklist.enclose (containers u) (nativeFrames u)).
 pose (out:=Worklist.project Key Traversal.policy Traversal.callerMode Traversal.initialState xs []).
 assert (T:Worklist.Executes Key Traversal.policy Traversal.callerMode
     (Worklist.scan Key Traversal.initialState xs::[]) out).
 { apply Worklist.exact_order. reflexivity. }
 apply Traversal.neutral in T. apply Traversal.calls in T.
 unfold out,xs in T. now rewrite T.
Qed.
Definition logical (u:NativeView):P.Surface.
Proof.
 destruct (compiledView u) as [s|] eqn:H;[exact s|].
 exfalso. rewrite frame_refinement in H. discriminate.
Defined.
Lemma installedFrames u:logical u=surface u.
Proof.
 unfold logical. generalize (frame_refinement u). generalize (surface u).
 generalize (compiledView u). intros [x|] t Q;[now injection Q|discriminate].
Qed.
Definition Fields:Type:=(bool*EditRender.Text*RowGeometry.Panel)%type.
Definition Display:Type:=(IntentTape.Sheet * option Fields)%type.
Definition fieldDec (a b:Fields):{a=b}+{a<>b}.
Proof. decide equality;[apply RowGeometry.equal|repeat decide equality]. Defined.
Definition displayDec (a b:Display):{a=b}+{a<>b}.
Proof. decide equality;[apply option_dec,fieldDec|apply IntentTape.equality]. Defined.
Definition displayKey (x:Object):Display:=
 let u:=fst x in let d:=logical u in
 let fields:=if OwnerPath.equal (nativeText u) (P.nativeText d) then
    if Rows.valid d then
      option_map (fun q=>(pure u,nativeText u,q)) (RowGeometry.inspect (geometry u))
    else None
  else None in (IntentTape.image (pure u) d,fields).
Section Map.
Variable D:Type.
Variable f:Object->D.
Definition worldMap (s:NativeState Object):NativeState D :=
 world D (map (fun z=>(fst z,option_map f (snd z))) (objects s)) (storage s).
Definition eventMap (x:InstructionEvent Object):InstructionEvent D :=
 instructionEvent D (ordinal x) (controlBits x) (abiWords x)
  (worldMap (successor x)) (response x) (map (fun z=>(fst z,f (snd z))) (copyView x)).
Definition callMap (c:Activation Object):Activation D :=
 activation D (operandsAtCall c) (worldMap (incoming c))
  (map eventMap (actions c)) (normalExit c) (resultAddress c).
Definition fieldMap (x:Field Object) :=
 field D (stamp x) (observedSite x) (object x) (complete x) (f (bytes x)).
Definition measuresMap (xs:Observations Object) :=
 observations D (option_map fieldMap (inputField xs)) (option_map fieldMap (outputField xs))
   (wireOut xs) (wireIn xs) (interrupted xs).
Definition mapped (e:Execution Object):Execution D :=
 execution D (receiver e) (globalsAtEntry e) (worldMap (initialWorld e))
   (callMap (encoder e)) (callMap (decoder e)) (map eventMap (setup e))
   (map eventMap (transport e)) (map eventMap (teardown e)) (option_map measuresMap (monitor e)).
End Map.

Definition display e:=mapped Display displayKey e.
Lemma terminal_map (xs:list (InstructionEvent Object)):forall w,
 terminal (worldMap Display displayKey w) (map (eventMap Display displayKey) xs)=
 worldMap Display displayKey (terminal w xs).
Proof. induction xs;intros;[reflexivity|apply IHxs]. Qed.
Lemma read_map args i w:
 readObject args i (objects (worldMap Display displayKey w))=
 option_map displayKey (readObject args i (objects w)).
Proof.
 unfold readObject. destruct (argument args i) as [a|];[|reflexivity].
 cbn [worldMap objects]. induction (objects w) as [|[k value] t IH];[reflexivity|].
 cbn [map fst snd lookupQt]. destruct (Z.eqb a k);auto.
Qed.
Lemma projected e:
 physicalEntry Display (display e)=option_map displayKey (initialObject abi e) /\
 physicalExit Display (display e)=option_map displayKey (finalObject abi e).
Proof.
 split;[apply read_map|].
 change (exitObject (reader abi) (callMap Display displayKey (decoder e))=option_map displayKey (finalObject abi e)).
 unfold finalObject,exitObject. cbn [callMap normalExit incoming actions operandsAtCall resultAddress].
 destruct (normalExit (decoder e));[rewrite terminal_map;apply read_map|reflexivity].
Qed.
Definition reference (e:Execution Object):Fields:=match initialObject abi e with
 | Some x=>let u:=fst x in (pure u,nativeText u,RowGeometry.installed (geometry u))
 | None=>(false,[],[]) end.
Definition bound (goal:IntentTape.Sheet) (e:Execution Object):Display:=(goal,Some (reference e)).
Definition assigned (u:NativeView) goal mode raw panel:=
 pure u=mode /\ nativeText u=raw /\
 Rows.checked mode (surface u)=Some (raw,goal) /\
 RowGeometry.placed (geometry u) panel.
Lemma installed x goal mode raw panel:
 displayKey x=(goal,Some (mode,raw,panel)) ->assigned (fst x) goal mode raw panel.
Proof.
 unfold displayKey,assigned. cbv zeta. rewrite installedFrames.
 destruct (OwnerPath.equal _ _) eqn:Q;[|discriminate].
 destruct (Rows.valid _) eqn:V;[|discriminate].
 destruct (RowGeometry.inspect _) as [p|] eqn:G;[|discriminate].
 cbn [option_map]. inversion 1;subst. split;[reflexivity|]. split;[reflexivity|]. split.
 - apply OwnerReplay.equal_iff in Q. unfold Rows.checked,Rows.projection. now rewrite V,<-Q.
 - now apply RowGeometry.recorded.
Qed.
Definition agreed (e:Execution Object) (d:Display):=
 exists x y mode raw panel,
 initialObject abi e=Some x /\ finalObject abi e=Some y /\
 snd d=Some (mode,raw,panel) /\
 assigned (fst x) (fst d) mode raw panel /\
 assigned (fst y) (fst d) mode raw panel /\
 P.nativeGate mode (surface (fst x)) (surface (fst y))=true /\
 forall p,P.observedAs p mode (surface (fst x)) (surface (fst y)).
Lemma documents e goal:
 physicalEntry Display (display e)=Some (bound goal e)->
 physicalExit Display (display e)=Some (bound goal e)->
 agreed e (bound goal e).
Proof.
 intros L R. destruct (projected e) as [X Y]. rewrite X in L. rewrite Y in R.
 unfold agreed,bound in *. destruct (reference e) as [[mode raw] panel].
 destruct (initialObject abi e) as [x|],(finalObject abi e) as [y|];try discriminate.
 cbn [option_map] in L,R. apply (f_equal (fun o=>match o with Some d=>d | None=>(goal,None) end)) in L,R.
 apply installed in L,R.
 exists x,y,mode,raw,panel. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 split;[exact L|]. split;[exact R|].
 assert (A:P.nativeGate mode (surface (fst x)) (surface (fst y))=true).
 { apply Rows.reflects. exists (raw,goal). exact (conj (proj1 (proj2 (proj2 L))) (proj1 (proj2 (proj2 R)))). }
 split;[exact A|]. intro p. exact (P.gate_evidence p _ _ _ A).
Qed.
Definition data e:=mapped ByteString (@snd NativeView ByteString) e.
Definition sheetG:=G Display displayDec.
(* No observably different native pair may disappear in the projection.
   The two directions use different evidence. Reconstruct the key from
   the physical word stream, installed geometry and measured fragments. *)
Lemma recover_key x goal mode raw panel:
 assigned (fst x) goal mode raw panel -> displayKey x=(goal,Some (mode,raw,panel)).
Proof.
 intros [M [T [P_ [A [rs [U [L Q]]]]]]].
 unfold Rows.checked,Rows.projection in P_. destruct (Rows.valid _) eqn:V;[|discriminate].
 injection P_ as E H.
 unfold displayKey. cbv zeta. rewrite installedFrames,V,T,E,M.
 assert (R:OwnerPath.equal raw raw=true) by (apply OwnerReplay.equal_iff;reflexivity).
 rewrite R,H. unfold RowGeometry.inspect. rewrite U,L,A.
 destruct (RowGeometry.equal panel panel);[reflexivity|contradiction].
Qed.
Theorem physical_iff e goal:
 agreed e (bound goal e) <->
 physicalEntry Display (display e)=Some (bound goal e) /\
 physicalExit Display (display e)=Some (bound goal e).
Proof.
 split;[|intros [I Z];now apply documents].
 intros [x [y [mode [raw [panel [X [Y [K [A [B _]]]]]]]]]].
 destruct (projected e) as [L R]. rewrite L,R,X,Y.
 cbn [option_map]. rewrite (recover_key _ _ _ _ _ A),(recover_key _ _ _ _ _ B).
 unfold bound in *. cbn [fst snd] in *. rewrite K. now split.
Qed.
Definition inspectViews e goal:
 {agreed e (bound goal e)} + {~agreed e (bound goal e)}.
Proof.
 destruct (option_dec displayDec (physicalEntry _ (display e)) (Some (bound goal e))) as [A|A].
 - destruct (option_dec displayDec (physicalExit _ (display e)) (Some (bound goal e))) as [B|B].
   + left. apply physical_iff. now split.
   + right;intro H. exact (B (proj2 (proj1 (physical_iff _ _) H))).
 - right;intro H. exact (A (proj1 (proj1 (physical_iff _ _) H))).
Defined.
Definition locate_native e goal (bad:~agreed e (bound goal e)):
 {k:nat|member k ids /\ ~sheetG k (bound goal e) (display e)}.
Proof.
 apply (cover_all _ displayDec (bound goal e) (display e)).
 intro H. apply bad,physical_iff,H.
Defined.
(* Only invert a short-circuit exit when the other successor is an
   actual constant refusal in the lifted program. A change to the
   decision structure must be re-derived, never guessed from PC order. *)
Definition rejects e:=match e with valueOf false=>true | _=>false end.
Lemma rejected p e xs:rejects e=true->runExpr p e xs=Some false.
Proof. destruct e as [[|]| |];intros H;try discriminate;reflexivity. Qed.
Fixpoint accepting e:option (list (Id*bool)):=
 match e with
 | valueOf b=>if b then Some [] else None
 | readAtPC site=>Some ((site,true)::[])
 | branch site yes no=>
     if rejects yes then option_map (cons (site,false)) (accepting no)
     else if rejects no then option_map (cons (site,true)) (accepting yes)
     else None end.
Definition activePath :=match accepting (cone callPlan) with Some xs=>xs|None=>[] end.
(* Reify the tested conjuncts of the source gate with none of the
   operations interpreted as a caller-supplied success flag. *)
Ltac operandsOf g :=
 lazymatch g with
 | andb ?x ?y=>let l:=operandsOf x in let r:=operandsOf y in constr:(l++r)
 | _=>constr:(g::[])
 end.
Definition checks (mode:bool) (a b:P.Surface):list bool.
Proof.
 let g:=eval cbv beta delta [P.nativeGate StructuralProgram.renderGate] in (P.nativeGate mode a b) in
 let gs:=operandsOf g in exact gs.
Defined.
Fixpoint allTrue xs:=match xs with []=>true | h::t=>andb h (allTrue t) end.
Lemma faithful_gates mode a b:allTrue (checks mode a b)=P.nativeGate mode a b.
Proof.
 unfold checks,P.nativeGate,StructuralProgram.renderGate. cbn [app allTrue].
 repeat match goal with |-context [andb ?u _]=>
   lazymatch u with
   | andb _ _=>fail
   | _=>destruct u;cbn [andb]
   end
 end;reflexivity.
Qed.
Definition atMost (a b:nat*nat):=
 orb (Nat.ltb (fst a) (fst b)) (andb (Nat.eqb (fst a) (fst b)) (Nat.leb (snd a) (snd b))).
Fixpoint linked
 (source:list ((nat*nat)*(nat*nat)*bool))
 (code:list (Id*Id*Id)) (steps:list (Id*bool)):bool:=
 match source,code,steps with
 | [],[],[]=>true
 | (first,last,expected)::ss,(site,row,column)::cs,(k,observed)::ts=>
   let q:=(small row,small column) in
   andb (I.eqb site k)
    (andb (if expected then observed else negb observed)
     (andb (atMost first q) (andb (atMost q last) (linked ss cs ts))))
 | _,_,_=>false end.
Definition sourceOrder:=linked StructuralProgram.sourceGates decisionSites activePath.
Lemma order_verified mode a b:
 accepting (cone callPlan)=Some activePath /\
 Datatypes.length activePath=Datatypes.length (checks mode a b) /\ sourceOrder=true.
Proof. split;[reflexivity|]. split;[reflexivity|vm_compute;reflexivity]. Qed.
Fixpoint readAll p owner hist (sites:list (Id*bool)) :=
 match sites with []=>True | (k,b)::more=>LocalRead p owner hist k b /\ readAll p owner hist more end.
Lemma through_plan p owner hist e:forall trace,
 accepting e=Some trace ->
 runExpr p e (directHistory p owner hist)=Some true -> readAll p owner hist trace.
Proof.
 induction e as [b|site|site yes L no R];intros trace E A.
 - destruct b;[injection E as <-;exact I|discriminate].
 - injection E as <-. split;[split;[exact A|eapply localDecision;exact A]|exact I].
 - cbn [runExpr] in A. destruct (decision _ _ _) as [b|] eqn:T;[|discriminate].
   assert (K:LocalRead p owner hist site b) by (split;[exact T|eapply localDecision;exact T]).
   cbn [accepting] in E. destruct (rejects yes) eqn:Y.
   + destruct b;[rewrite (rejected _ _ _ Y) in A;discriminate|].
     destruct (accepting no) as [tail|] eqn:N;[|discriminate].
     injection E as <-. split;[exact K|now apply R].
   + destruct (rejects no) eqn:N;[|discriminate].
     destruct b;[|rewrite (rejected _ _ _ N) in A;discriminate].
     destruct (accepting yes) as [tail|] eqn:C;[|discriminate].
     injection E as <-. split;[exact K|now apply L].
Qed.
Fixpoint firstFailure (xs:list bool) (sites:list (Id*bool)):option (Id*bool) :=
 match xs,sites with
 | false::_,h::_=>Some h
 | true::t,_::rest=>firstFailure t rest
 | _,_=>None end.
Lemma first_wrong p owner hist xs:forall sites,
 Datatypes.length sites=Datatypes.length xs->
 readAll p owner hist sites -> allTrue xs=false ->
 exists k b pre rest, firstFailure xs sites=Some (k,b) /\
 xs=pre++false::rest /\ allTrue pre=true /\ LocalRead p owner hist k b.
Proof.
 induction xs as [|[|] t IH]; intros [|[k b] ss] N R A;try discriminate.
 - destruct R as [H T]. destruct (IH ss ltac:(now injection N) T A)
     as [site [polarity [pre [post [I [X [Q V]]]]]]].
   exists site,polarity,(true::pre),post;cbn [firstFailure app allTrue andb]. rewrite X in *;auto.
 - exists k,b,[],t. repeat split;try reflexivity;apply R.
Qed.
(* The comparator's operands are read twice: before logical conversion
   and through the exact replay projection. Both lookups must use the
   same pointer in the same invocation, including absence on either side. *)
Section Reinterpret.
Variable V:Type.
Variable convert:Object->V.
Definition slots (xs:list (Z*Object)):=map (fun pair=>(fst pair,convert (snd pair))) xs.
Definition sampleKey (x:Event Object):Event V:=event V (answer x) (slots (captures x)).
Definition cursorKey (c:Cursor Object):Cursor V:=cursor (now c) (map sampleKey (rest c)) (past c).
Lemma pointers q xs:
 atPointer q (slots xs)=option_map convert (atPointer q xs).
Proof.
 induction xs as [|[p obj] xs IH];[reflexivity|].
 unfold slots in *. cbn [map atPointer fst snd].
 destruct (Z.eqb p q);auto.
Qed.
Lemma event_list xs port other:
 map emit (map (projectStep port) (map (eventMap V convert) xs))=
 map sampleKey (map emit (map (projectStep other) xs)).
Proof.
 induction xs as [|s t IH];[reflexivity|]. cbn [map]. rewrite IH. reflexivity.
Qed.
Lemma common_entry e:
 start (receiptOf (project abi (mapped V convert e)))=cursorKey (start (receiptOf (project abi e))).
Proof.
 unfold start,receiptOf,project,mapped,chronology,cursorKey.
 cbn [lead between suffixSteps body projectCall callMap setup transport teardown encoder decoder
      active entryData logData rest past now initialWorld receiver globalsAtEntry thisPtr
      processMemory addresses storage worldMap encodeCall decodeCall actions].
 rewrite !map_append. repeat f_equal;apply event_list.
Qed.
Lemma castSegment p d r:
 segment p d (cursorKey r)=option_map cursorKey (segment p d r).
Proof.
 destruct r as [state_ events_ history_]. unfold segment,cursorKey. cbn [now past rest].
 revert state_ history_. induction events_ as [|ev t IH];intros st h;cbn [until map];
 destruct (match stack st with []=>I.eqb (pc st) d | _=>false end);try reflexivity.
 assert (K:enact p st (sampleKey ev)=enact p st ev) by reflexivity.
 rewrite K. destruct (enact p st ev);auto.
Qed.
Lemma castSteps p xs:forall r,
 advance p xs (cursorKey r)=option_map cursorKey (advance p xs r).
Proof.
 induction xs;intros r;[reflexivity|]. cbn [advance]. rewrite castSegment.
 destruct (segment p a r);[apply IHxs|reflexivity].
Qed.
Lemma sameBinding p r:
 readBinding p (cursorKey r)=
 option_map (fun z=>(convert (fst z),convert (snd z))) (readBinding p r).
Proof.
 unfold readBinding,cursorKey. cbn [now rest].
 destruct (fetch p _) as [op|],(rest r) as [|ev t];try reflexivity.
 destruct (args op) as [|_ [|a [|b [|c rest_]]]];try reflexivity.
 cbv zeta. destruct (scalar _ _ a) as [l|];[|reflexivity].
 destruct (scalar _ _ b) as [h|];[|reflexivity].
 cbn [captures sampleKey map]. rewrite !pointers.
 destruct (atPointer l (captures ev)),(atPointer h (captures ev));reflexivity.
Qed.

End Reinterpret.
Definition compareFields x y at_ hist :=
 let a:=surface (fst (x:Object)) in let b:=surface (fst (y:Object)) in let mode:=pure (fst x) in
 (forall paragraph,P.observedAs paragraph mode a b) \/
 sourceOrder=true /\ exists k bit left right,
 firstFailure (checks mode a b) activePath=Some (k,bit) /\
 checks mode a b=left++false::right /\ allTrue left=true /\ LocalRead image at_ hist k bit.
Lemma diagnose x y at_ hist:
 runExpr image (cone callPlan) (directHistory image at_ hist)=Some true->
 compareFields x y at_ hist.
Proof.
 intros Eq. unfold compareFields. cbv zeta.
 destruct (P.nativeGate (pure (fst x)) (surface (fst x)) (surface (fst y))) eqn:K.
 - left. intros paragraph. exact (P.gate_evidence _ _ _ _ K).
 - right. destruct (order_verified (pure (fst x)) (surface (fst x)) (surface (fst y))) as [O [L Bound]].
   split;[exact Bound|].
   exact (first_wrong _ _ _ _ _ L (through_plan _ _ _ _ _ O Eq)
             (eq_trans (faithful_gates _ _ _) K)).
Qed.
Definition compared (e:Execution Object):=
 forall before after,
 let actual:=receiptOf (project abi (display e)) in
 advance image (prefix callPlan) (start actual)=Some before->
 advance image (suffix callPlan) before=Some after->
 let at_:=pc (now before) in let hist:=past after in
 runExpr image (cone callPlan) (directHistory image at_ hist)=Some true->
 (forall x y,initialObject abi e=Some x ->finalObject abi e=Some y -> compareFields x y at_ hist) /\
 exists first last,advance image (prefix callPlan) (start (receiptOf (project abi e)))=Some first /\
 advance image (suffix callPlan) first=Some last /\
 before=cursorKey Display displayKey first /\ after=cursorKey Display displayKey last /\
 match readBinding image first with
 | None=>readBinding image before=None
 | Some (x,y)=>readBinding image before=Some (displayKey x,displayKey y) /\
               compareFields x y at_ hist end.
Theorem comparison_projection e: compared e.
Proof.
 intros before after actual B A herePC hist Eq.
 split;[intros;now apply diagnose|]. unfold actual,display in B. rewrite common_entry,castSteps in B.
 destruct (advance image (prefix callPlan) _) as [first|] eqn:X;[|discriminate].
 injection B as <-. rewrite castSteps in A.
 destruct (advance image (suffix callPlan) _) as [last|] eqn:Y;[|discriminate].
 injection A as <-. exists first,last. split;[reflexivity|]. split;[exact Y|].
 split;[reflexivity|]. split;[reflexivity|]. rewrite sameBinding.
 destruct (readBinding image first) as [[x y]|];[|reflexivity].
 split;[reflexivity|now apply diagnose].
Qed.
(* For a concrete history, decide the original guarded formulas in
   derivation order. This does not assume that the set is empty, that
   a given history is reachable, or that any member holds in general. *)
Definition inspectSource D dec d e:
 {k:nat|member k ids /\ ~G D dec k d e} + {forall k,member k ids->G D dec k d e}.
Proof.
 pose (a:=project abi e).
 pose (tree:=sourceProof image callPlan abi D dec d a).
 destruct (inspect tree) as [ok|k V].
 - right. intros k _ Q M. exact (ok k Q M).
 - left. exists k. split.
   + rewrite <-(fixed D dec d a). exact (found tree k V).
   + destruct V as [Q [M N]]. intro H. exact (N (H Q M)).
Defined.
(* If no successful trace exists, the result must expose a real
   unsynchronized prefix in the supplied stream, not just a content
   mismatch at the final observation. *)
Definition firstDivergence d e:=
 let a:=project abi (display e) in
 exists i k,prefixFailure image (initial (entryData (receiptOf a))) (chronology a) O i /\
    member k ids /\ ~sheetG k d (display e).
Lemma no_return d e:controlPossible=false -> firstDivergence d e.
Proof.
 intro N. destruct (writer_coverage _ displayDec d (display e)) as [[b V]|F];[|exact F].
 pose proof (actualTrace _ _ _ _ _ V) as T.
 pose proof (synchronized_path _ _ _ _ T) as Y.
 assert (E:evaluates image (initial (entryData (receiptOf (project abi (display e))))) b).
 { apply (proj2 (faithful Display _ _ _)). eexists;exact Y. }
 pose proof (Progress.initial_live _ _ _ E (small (count image))) as H.
 unfold controlPossible in N. congruence.
Qed.
Definition discrepancy d e :=(exists k,member k ids /\ ~sheetG k d (display e)) /\
 compared e /\ (controlPossible=false->firstDivergence d e).
Definition measured e p:=attach abi measuredSites (data e) p.
Definition byteFault d e p :=exists k,member k ids /\
 ~G ByteString wire_dec k d (measured e p).
(* An accepted packet must describe the same two operand occurrences
   in the byte and display projections. Neither the document values nor
   equality of the two compared operands is required to find the pair. *)
Definition actualComparison e p :=
 exists l h first x y,comparisons p=(l,h)::[] /\
   advance image (prefix callPlan) (start (receiptOf (project abi e)))=Some first /\
   readBinding image first=Some (x,y) /\
   snd x=bytes l /\ snd y=bytes h /\
   advance image (prefix callPlan) (start (receiptOf (project abi (display e))))=
     Some (cursorKey Display displayKey first) /\
   readBinding image (cursorKey Display displayKey first)=Some (displayKey x,displayKey y).
Lemma both_operands e p w r:
 partsAgree abi measuredSites (data e) w r p=true->actualComparison e p.
Proof.
 intro K. unfold partsAgree in K. destruct (andb_proj _ _ K) as [_ M].
 change (matchesCall image callPlan (receiptOf (project abi (data e))) p=true) in M.
 destruct (call_values _ _ _ _ M) as [l [h [before [C [T Q]]]]].
 unfold data in T. rewrite common_entry,castSteps in T.
 destruct (advance image _ _) as [first|] eqn:A;[|discriminate].
 injection T as <-. rewrite sameBinding in Q.
 destruct (readBinding image first) as [[x y]|] eqn:B;[|discriminate].
 injection Q as X Y. exists l,h,first,x,y. split;[exact C|]. split;[exact A|].
 split;[exact B|]. split;[exact X|]. split;[exact Y|].
 unfold display. rewrite common_entry,castSteps,A,sameBinding,B. now split.
Qed.
Definition byteEvidence e p :=
 match pair p abi measuredSites with
 | None=>forall d,byteFault d e p
 | Some (w,r)=>
   let d:=bytes (entry_ w) in
   byteFault d e p \/
   (checkedPacket abi measuredSites p /\
    locatedSlots p (writer abi) w /\ locatedSlots p (reader abi) r /\
    entryVisits writerEntries O (steps p)=receipts writerEntries (calls p) /\
    (forall c path,member c (calls p)->routeAt writerEntries (function_ c)=Some path->
       exists sub,childOf p path c=Some sub /\ consistent p measuredSites path c sub=true /\
          sharedInputs p c sub /\ object (exit_ sub)=object (exit_ c) /\ bytes (exit_ sub)=bytes (exit_ c)) /\
    exactActivation p w (encoder (data e)) /\ exactActivation p r (decoder (data e)) /\
    resultAddress (decoder (data e))=Some (object (exit_ r)) /\
    map stampOf (steps p)=map signature (chronology (project abi (data e))) /\
    actualComparison e p /\
    independentCuts image callPlan (receiptOf (project abi (data e))) p /\
    (forall k,member k ids->G ByteString wire_dec k d (measured e p)) /\
    physicalEntry ByteString (data e)=Some d /\
    physicalExit ByteString (data e)=Some d /\ sameOperands p d=true)
 end.

Lemma byte_result e p:byteEvidence e p.
Proof.
 destruct (option_dec (fun a b:bool=>ltac:(decide equality)) (checkObserved p) (Some true)) as [OK|N].
 - unfold byteEvidence. destruct (pair p abi measuredSites) as [[w r]|] eqn:J.
   + destruct (partsAgree abi measuredSites (data e) w r p) eqn:Q.
     2:{ left. assert (N:selectMonitor abi measuredSites (data e) p=None).
         { unfold selectMonitor. now rewrite J,Q. }
         destruct (capture_missing (bytes (entry_ w)) p (data e) N) as [k F]. now exists k. }
     destruct (inspectSource ByteString wire_dec (bytes (entry_ w)) (measured e p)) as [[k Fail]|marks].
     { left. exists k;exact Fail. }
     right. split;[exact (proj1 (checkObserved_exact p) OK)|].
     destruct (pair_bindings _ _ _ _ _ J) as [W R].
     split;[exact W|]. split;[exact R|].
     destruct (writer_evidence p (accepted_writer p OK)) as [E C].
     split;[exact E|]. split;[exact C|].
     destruct (aligned_activations _ _ _ _ _ _ J Q) as [W_ [R_ D_]].
     split;[exact W_|]. split;[exact R_|]. split;[exact (D_ eq_refl)|].
     split;[exact (aligned_sequence _ _ _ _ _ _ Q)|]. split;[exact (both_operands _ _ _ _ Q)|].
     split;[apply exact_cuts;exact (proj1 (andb_proj _ _ (proj1 (andb_proj _ _ Q))))|].
     split;[exact marks|]. destruct (capture_closes _ _ _ marks) as [A [B _]].
     exact (conj A (conj B (measured_operands _ _ _ marks))).
   + unfold checkObserved,verdict in OK. rewrite J in OK;discriminate.
 - destruct (inspectWriters p) eqn:Audited.
   2:{ unfold byteEvidence. rewrite (failed_audit p abi measuredSites Audited).
       intro d. destruct (invalid_writer p Audited d (data e)) as [k T];now exists k. }
   pose proof (diagnoseObserved p N) as D. unfold diagnosed in D.
   unfold byteEvidence. destruct (pair p abi measuredSites) as [[w r]|].
   + left. destruct (D (data e)) as [k H]. exists k;exact H.
   + intro d. destruct (D d (data e)) as [k H]. exists k;exact H.
Qed.

Definition recordingEvidence e r :=
 let p:=received r in
 if intact r then
    p=proposed r /\ payloadBytes p=originalBytes r /\ byteEvidence e p
 else payloadBytes (proposed r)<>originalBytes r /\ lost p=true /\ forall d,byteFault d e p.
Lemma record_result e r:recordingEvidence e r.
Proof.
 unfold recordingEvidence. cbv zeta.
 pose proof (byte_result e (received r)) as B.
 destruct (intact r) eqn:I.
 - destruct (accepted_wire _ I) as [C H]. exact (conj C (conj H B)).
 - destruct (rejected_wire _ abi measuredSites I) as [C [L H]].
   unfold byteEvidence in B. rewrite H in B. exact (conj C (conj L B)).
Qed.

(* A disagreement can be located without assuming that observation,
   replay, a normal return or any of the residuals succeeded. *)
Definition phase e:=project abi (display e).
Definition firstState e:=initial (entryData (receiptOf (phase e))).
Definition checkedResult d e:=
 match loadedImage,resolvePlan with
 | Some model, Some plan=>Replay.output model plan Display displayDec d
                                       (receiptOf (phase e))
 | _,_=>None end.
Definition completeTrace d e :=
 let source:=receiptOf (phase e) in
 let begin:=firstState e in
 let events:=chronology (phase e) in
 physicalEntry Display (display e)=Some d /\
 physicalExit Display (display e)=Some d /\
 agreed e d /\
 watched image begin events /\
 (exists b,allVisits image writerEntries begin events b /\
           plays image begin (map emit events) b /\ evaluates image begin b /\
           Multiplicity.measuredCount _ (display e) b) /\
 replayDispatch _ (display e)=map (expected writerRoute) (choices events) /\
 (forall k,member k ids->sheetG k d (display e)) /\
 checkedResult d e=Some d /\
 evaluates image begin true /\ controlPossible=true /\
 (exists c q,advance image (prefix callPlan) (start source)=Some c /\
      advance image (suffix callPlan) c=Some q /\ finish image q=Some true /\
      Decisions image (pc (now c)) (past q) (cone callPlan) true).
Definition checkVersion target e p :=
 discrepancy (bound target e) e \/ (completeTrace (bound target e) e /\ recordingEvidence e p).

Theorem version_result goal e p :checkVersion goal e p.
Proof.
 unfold checkVersion. set (target:=bound goal e).
 destruct (inspectViews e goal) as [Docs|Bad].
 2:{ left. split;[|split;[apply comparison_projection|apply no_return]]. destruct (locate_native _ _ Bad) as [k H]. now exists k. }
 destruct (proj1 (physical_iff e goal) Docs) as [I Z].
 destruct (writer_coverage _ displayDec target (display e)) as [H|[i [k [_ W]]]].
 2:{ left. split;[now exists k|split;[apply comparison_projection|apply no_return]]. }
 destruct (inspectSource Display displayDec target (display e)) as [[k Fail]|all].
 { left. split;[now exists k|split;[apply comparison_projection|apply no_return]]. }
 right. split;[|apply record_result].
 split;[exact I|]. split;[exact Z|].
 split;[exact Docs|]. split.
 { pose proof (allSource _ _ _ _ _ _ (fixed _ _) _ _ all) as S.
   unfold sourceProof,requireEvidence in S.
   pose proof (alignedWindows _ _ _ _ _ S) as U. unfold syncPoint in U.
   exact (watched_all _ _ _ _ U). }
 split.
 { destruct H as [b V]. exists b.
   pose proof (actualTrace _ _ _ _ _ V) as T.
   pose proof (synchronized_path _ _ _ _ T) as Y.
   split;[exact V|]. split;[exact Y|]. split.
   - apply (proj2 (faithful Display image (firstState e) b)).
     eexists;exact Y.
   - exact (Multiplicity.bound _ _ _ T). }
 split;[apply source_dispatch|]. split;[exact all|].
 pose proof (closes _ displayDec _ (fun a=>a) target (display e) all) as B.
 split.
 - unfold checkedResult. rewrite loaded,actual_binding. exact (proj1 (proj2 (proj2 B))).
 - split;[exact (proj2 (proj2 (proj2 B)))|].
   split;[exact (Progress.initial_live _ _ _ (proj2 (proj2 (proj2 B))) _)|].
   exact (comparison_scope _ displayDec _ _ all).
Qed.

(* Every prefix uses the observed document after this edit, before
   serialization. The same occurrence is used for both projections. *)
Definition baseline (e:Execution Object):=
 match initialObject abi e with
 | Some o=>wanted (fst o)
 | None=>IntentTape.sheet [] [] end.
(* Demand the same result on a flat history of instructions, before
   any auxiliary caller has supplied a segmentation of the two calls.
   Compare directly with the objects read at entry and at ret. *)
Definition nativeRun := @recover Object abi (encodeSite measuredSites) (decodeSite measuredSites).
Definition entrySpan (h:Stream Object):=
 gatherAt (encodeSite measuredSites) (writer abi) (originWorld h) (records h).
Definition exitSpan (h:Stream Object):=
 let w:=entrySpan h in
 followReader (decodeSite measuredSites) abi w.
Definition comparedObjects (h:Stream Object) :=
 exists x y,
 suppliedObject (entrySpan h)=Some x /\ producedObject (exitSpan h)=Some y /\
 let u:=fst x in let v:=fst y in
 let panel:=RowGeometry.installed (geometry u) in
 assigned u (wanted u) (pure u) (nativeText u) panel /\
 assigned v (wanted u) (pure u) (nativeText u) panel /\
 forall paragraph,P.observedAs paragraph (pure u) (surface u) (surface v).
Definition sameOccurrence (h:Stream Object) e :=
 linkedStream abi (encodeSite measuredSites) (decodeSite measuredSites) h e.
Lemma preserves_stream h e:sameOccurrence h e->
 agreed e (bound (baseline e) e)->comparedObjects h.
Proof.
 intros [_ [_ [_ [A B]]]] J. destruct J as [x [y [mode [raw [panel J]]]]].
 destruct J as [L [R [T [X [Y [_ H]]]]]].
 unfold comparedObjects,exitSpan,entrySpan. exists x,y. split;[now rewrite <-A|]. split;[now rewrite <-B|].
 unfold bound,baseline,reference in T,X,Y. rewrite L in T,X,Y.
 cbn [fst snd] in T,X,Y. injection T as T1 T2 T3. subst. exact (conj X (conj Y H)).
Qed.
(* Lift every replay read to two independent values at the same address.
   The first is the copy. The second is the public Qt store immediately
   BEFORE this instruction. Neither value is substituted for the other.
   An address that no longer denotes an object yields None, even if the
   observer still holds a copy. *)
Definition Duplex:Type:=(Display*option Display)%type.
Definition duplexDec (x y:Duplex):{x=y}+{x<>y}.
Proof. decide equality;[apply option_dec,displayDec|apply displayDec]. Defined.
Definition paired d:Duplex:=(d,Some d).
Definition stored (x:Object):=paired (displayKey x).
Definition joinedSlots (q:NativeState Object) (xs:list (Z*Object)):=
 map (fun x=>(fst x,(displayKey (snd x),option_map displayKey (lookupQt (fst x) (objects q))))) xs.
Definition joinOne q (a:InstructionEvent Object):=
 instructionEvent Duplex (ordinal a) (controlBits a) (abiWords a)
   (worldMap Duplex stored (successor a)) (response a) (joinedSlots q (copyView a)).
Fixpoint joinHistory q xs :=
 match xs with
 | []=>[]
 | x::t=>joinOne q x::joinHistory (successor x) t end.
Definition joinedActivation (a:Activation Object):=
 activation Duplex (operandsAtCall a) (worldMap Duplex stored (incoming a))
   (joinHistory (incoming a) (actions a)) (normalExit a) (resultAddress a).
Definition joint (e:Execution Object) :=
 let w:=encoder e in let r:=decoder e in
 execution Duplex (receiver e) (globalsAtEntry e) (worldMap Duplex stored (initialWorld e))
   (joinedActivation w) (joinedActivation r) (joinHistory (initialWorld e) (setup e))
   (joinHistory (terminal (incoming w) (actions w)) (transport e))
   (joinHistory (terminal (incoming r) (actions r)) (teardown e))
   (option_map (measuresMap Duplex stored) (monitor e)).
Definition joinedRun e:=receiptOf (project abi (joint e)).
Definition flatHistory (e:Execution Object):=
 setup e++actions (encoder e)++transport e++actions (decoder e)++teardown e.
Definition pool q xs:=map emit (map (projectStep None) (joinHistory q xs)).
Lemma jointList ptr xs:forall q,
 map emit (map (projectStep ptr) (joinHistory q xs))=pool q xs.
Proof.
 induction xs as [|h t IH];intro q;[reflexivity|].
 unfold pool in *. cbn [joinHistory map]. rewrite IH. reflexivity.
Qed.
Lemma jointAppend xs tail:forall q,
 pool q (xs++tail)=pool q xs++pool (terminal q xs) tail.
Proof.
 induction xs as [|h t IH];intro q;[reflexivity|].
 unfold pool in *. cbn [app joinHistory map terminal]. now rewrite IH.
Qed.
Lemma continuum h:
 let e:=nativeRun h in
 logData (joinedRun e)=pool (originWorld h) (records h).
Proof.
 pose proof (recovered abi (encodeSite measuredSites) (decodeSite measuredSites) h) as K.
 fold (nativeRun h) in K.
 destruct K as [F [U [V _]]].
 intro e. fold e in F,U,V. unfold joinedRun,receiptOf,project,joint,chronology.
 cbn [setup transport teardown encoder decoder logData lead between suffixSteps encodeCall decodeCall projectCall body joinedActivation actions].
 rewrite !map_append. rewrite !jointList. rewrite <-F.
 rewrite !jointAppend. change (initialWorld e) with (originWorld h).
 rewrite <-U,<-V. reflexivity.
Qed.
Lemma address_equal p q:Z.eqb p q=true->p=q.
Proof.
 assert (positive_equal:forall a b,PosDef.Pos.eqb a b=true->a=b).
 { induction a;destruct b;cbn;intros E;try discriminate;try reflexivity;f_equal;auto. }
 destruct p,q;cbn;intros E;try discriminate;try reflexivity;f_equal;auto.
Qed.
Lemma slotsAt q ptr xs:
 atPointer ptr (joinedSlots q xs)=
 option_map (fun o=>(displayKey o,option_map displayKey (lookupQt ptr (objects q)))) (atPointer ptr xs).
Proof.
 induction xs as [|[p o] t IH];[reflexivity|].
 unfold joinedSlots in *. cbn [map fst snd atPointer].
 destruct (Z.eqb p ptr) eqn:E;[|exact IH].
 apply address_equal in E. now subst.
Qed.
Fixpoint readAt (q:NativeState Object) xs n ptr :=
 match xs,n with
 | [],_=>None
 | x::_,O=>Some (atPointer ptr (copyView x),lookupQt ptr (objects q))
 | x::tail,S k=>readAt (successor x) tail k ptr end.
Definition authentic h n ptr d:=
 exists copy actual,readAt (originWorld h) (records h) n ptr=Some (Some copy,Some actual) /\
 displayKey copy=d /\ displayKey actual=d.
Lemma jointRead h n ptr d:
 Correspondence.sample (logData (joinedRun (nativeRun h))) n ptr=Some (paired d)<->authentic h n ptr d.
Proof.
 rewrite (continuum h). unfold authentic.
 generalize (originWorld h) (records h). intros q xs. revert q n.
 induction xs as [|x t IH];intros q [|n];cbn [readAt];
 try solve [split;[discriminate|intros [a [b [E _]]];discriminate]].
 2:{ exact (IH (successor x) n). }
 unfold pool. cbn [joinHistory map Correspondence.sample projectStep emit modelView captures joinOne copyView].
 rewrite slotsAt. unfold paired.
 destruct (atPointer _ _) as [a|],(lookupQt _ _) as [b|];cbn [option_map];
 split;try discriminate;try solve [intros [u [v [Q _]]];discriminate].
 - intro H. injection H as X Y. exists a,b;auto.
 - intros [u [v [Q [X Y]]]]. injection Q as -> ->. now rewrite X,Y.
Qed.
Definition readInput p plan (r:Run Duplex):=
 Correspondence.measured (inputReg plan) (segment p (inputPC plan) (start r)).
Lemma entrance p plan d (r:Run Duplex):
 Replay.output p plan Duplex duplexDec d r=Some d->
 observe r (readInput p plan r)=Some d.
Proof.
 unfold Replay.output,encode,matchInput,readInput,source.
 destruct (segment p _ _) as [u|] eqn:U;[|discriminate].
 rewrite (observe_measured _ _ _ (segmentAligned _ _ _ _ _ (originAligned r) U)).
 destruct (observeAt _ _) as [x|];[|discriminate].
 destruct (duplexDec d x);[congruence|discriminate].
Qed.
Lemma alignedAll {D} p stops (r:Run D):
 forall c z,alignedLog r c->advance p stops c=Some z->alignedLog r z.
Proof.
 induction stops as [|h t IH];intros c z L;cbn [advance].
 - now injection 1 as <-.
 - destruct (segment p h c) as [u|] eqn:H;[|discriminate].
   apply IH. exact (segmentAligned _ _ _ _ _ L H).
Qed.
Lemma rawOperands {D} p plan dec d (r:Run D):
 satisfies (frontier (proofPlan p plan D dec d r))->
 exists c i l h,advance p (prefix plan) (start r)=Some c /\
 fetch p (pc (now c))=Some i /\ operandData (now c) i=Some (l,h) /\
 Correspondence.sample (logData r) (Datatypes.length (past c)) l=Some d /\
 Correspondence.sample (logData r) (Datatypes.length (past c)) h=Some d.
Proof.
 intro T. unfold proofPlan in T.
 destruct (chain_inv _ _ _ _ _ _ T) as [c [C M]].
 destruct (guard_inv _ _ _ M) as [V U].
 destruct (chain_inv _ _ _ _ _ _ U) as [z [_ K]].
 repeat match type of K with
 | satisfies (frontier (guard _ _ _))=>apply guard_inv in K;destruct K as [_ K]
 end.
 destruct (readBinding p c) as [[x y]|] eqn:E;[|discriminate].
 unfold reduceEquality,relay in K. apply parts in K. destruct K as [P R].
 apply parts in R. destruct R as [Q _].
 pose proof (discharge _ P) as X. pose proof (discharge _ Q) as Y.
 cbn [frozen inspected otherwise fst snd] in X,Y.
 injection X as <-. injection Y as <-.
 unfold readBinding in E. cbv zeta in E.
 destruct (fetch p _) as [i|] eqn:F;[|discriminate].
 destruct (rest c) as [|ev t] eqn:A;[discriminate|].
 destruct (args i) as [|a [|b [|u [|v tail]]]] eqn:J;try discriminate.
 destruct (scalar _ _ b) as [l|] eqn:L;[|discriminate].
 destruct (scalar _ _ u) as [h|] eqn:H;[|discriminate].
 exists c,i,l,h. split;[exact C|]. split;[exact F|]. split.
 - unfold operandData. rewrite J. cbv zeta. now rewrite L,H.
 - pose proof (alignedAll _ _ _ _ _ (originAligned r) C) as B.
   assert (G:forall ptr,Correspondence.sample (logData r) (Datatypes.length (past c)) ptr=
          atPointer ptr (captures ev)).
   { intro ptr. specialize (B O ptr).
     assert (add:forall n,n+0=n) by (induction n;cbn;congruence).
     rewrite add,A in B. exact B. }
   rewrite !G. destruct (atPointer l _),(atPointer h _);split;congruence.
Qed.
Definition usedFrom h d :=
 let r:=joinedRun (nativeRun h) in
 exists start_ inPtr end_ outPtr call_ i l u,
 readInput image callPlan r=Some (start_,inPtr) /\
 exitCoordinate image callPlan Duplex duplexDec (paired d) r=Some (end_,outPtr) /\
 advance image (prefix callPlan) (start r)=Some call_ /\
 fetch image (pc (now call_))=Some i /\ operandData (now call_) i=Some (l,u) /\
 authentic h start_ inPtr d /\ authentic h end_ outPtr d /\
 authentic h (Datatypes.length (past call_)) l d /\
 authentic h (Datatypes.length (past call_)) u d.
Definition checkedSources h d:=
 (exists k,member k ids /\ ~G Duplex duplexDec k (paired d) (joint (nativeRun h))) \/
 usedFrom h d.
Theorem physical_reads h d:checkedSources h d.
Proof.
 pose (e:=joint (nativeRun h)).
 destruct (inspectSource Duplex duplexDec (paired d) e) as [[k V]|all].
 { left;exists k;exact V. }
 right. destruct (projection_closes _ _ _ _ _ _ (fixed _ _) (paired d) e all) as [_ [T _]].
 unfold chainProof,relay in T. apply parts in T. destruct T as [K _].
 pose proof (eq_sym (discharge _ K)) as Y.
 pose proof (entrance _ _ _ _ Y) as X.
 rewrite exit_read in Y.
 destruct (rawOperands _ _ _ _ _ K) as [c [i [l [u [A [B [C [L U]]]]]]]].
 unfold usedFrom,joinedRun. cbv zeta. fold e.
 destruct (readInput _ _ _) as [[a p]|] eqn:S;[|discriminate].
 destruct (exitCoordinate _ _ _ _ _ _) as [[b q]|] eqn:F;[|discriminate].
 exists a,p,b,q,c,i,l,u. split;[reflexivity|]. split;[reflexivity|].
 split;[exact A|]. split;[exact B|]. split;[exact C|].
 repeat split;apply jointRead;assumption.
Qed.

(* An equality after display normalization must not hide a prior
   discrepancy in the supplied records. A residual on a raw record is
   diagnostic: a harmless difference in Qt identities or glyph splitting
   is not by itself a visible change. There is no independent reference
   document, expected byte string or selected field. *)
Definition fullDec (x y:Object):{x=y}+{x<>y}.
Proof. repeat decide equality. Defined.
Definition originalReads (e:Execution Object) x :=
 let r:=receiptOf (project abi e) in
 finalObject abi e=Some x /\
 source image callPlan Object r=Some x /\
 Replay.output image callPlan Object fullDec x r=Some x /\
 exists c i l h,advance image (prefix callPlan) (start r)=Some c /\
   fetch image (pc (now c))=Some i /\ operandData (now c) i=Some (l,h) /\
   Correspondence.sample (logData r) (Datatypes.length (past c)) l=Some x /\
   Correspondence.sample (logData r) (Datatypes.length (past c)) h=Some x.
Definition beforeProjection (e:Execution Object) :=
 match initialObject abi e with
 | None=>forall x,exists k,member k ids /\ ~G Object fullDec k x e
 | Some x=>(exists k,member k ids /\ ~G Object fullDec k x e) \/ originalReads e x
 end.
Lemma unprojected e: beforeProjection e.
Proof.
 unfold beforeProjection. destruct (initialObject abi e) as [x|] eqn:I.
 2:{ intro x. destruct (cover_all Object fullDec x e) as [k F].
     { intros [H _]. congruence. }
     now exists k. }
 destruct (inspectSource Object fullDec x e) as [[k V]|all].
 { left. exists k. exact V. }
 right. unfold originalReads. cbv zeta.
 destruct (projection_closes _ _ _ _ _ _ (fixed _ _) x e all) as [F [T _]].
 unfold chainProof,relay in T. apply parts in T. destruct T as [K _].
 pose proof (eq_sym (discharge _ K)) as Y.
 split;[exact F|]. split.
 - unfold Replay.output,encode,matchInput in Y.
   destruct (source _ _ _ _) as [u|] eqn:U;[|discriminate].
   destruct (fullDec x u);[congruence|discriminate].
 - exact (conj Y (rawOperands _ _ _ _ _ K)).
Qed.

(* A single decision covers the four live reads and the original
   history. A proof that the unpaired display is correct alone cannot
   certify the history if the independent read failed. *)
Definition rawAudit target h packet :=
 let e:=nativeRun h in let d:=bound target e in
 sameOccurrence h e /\ beforeProjection e /\
 ((discrepancy d e \/
   (exists k,member k ids /\ ~G Duplex duplexDec k (paired d) (joint e))) \/
  (usedFrom h d /\ completeTrace d e /\ recordingEvidence e packet)).
Lemma raw_result target h packet:rawAudit target h packet.
Proof.
 pose proof (recovered abi (encodeSite measuredSites) (decodeSite measuredSites) h) as K.
 unfold rawAudit. cbv zeta. split;[exact K|]. split;[apply unprojected|].
 destruct (version_result target (nativeRun h) packet) as [F|V].
 - left;now left.
 - destruct (physical_reads h (bound target (nativeRun h))) as [F|A].
   + left;now right.
   + right. exact (conj A V).
Qed.
Definition streamClaim h packet :=
 let e:=nativeRun h in
 rawAudit (baseline e) h packet /\
 (~comparedObjects h->exists k,member k ids /\ ~sheetG k (bound (baseline e) e) (display e)).
Theorem stream_result h packet:streamClaim h packet.
Proof.
 unfold streamClaim. cbv zeta. split;[apply raw_result|].
 intro N. pose proof (recovered abi (encodeSite measuredSites) (decodeSite measuredSites) h) as K.
 destruct (version_result (baseline (nativeRun h)) (nativeRun h) packet) as [[F _]|[[_ [_ [A _]]] _]].
 - exact F.
 - exfalso. exact (N (preserves_stream h (nativeRun h) K A)).
Qed.
Theorem round_trip :
 (forall h packet,streamClaim h packet) /\
 (forall e packet,checkVersion (baseline e) e packet) /\
 forall p limit cap ceiling refs themeOf supplied
 base rich ticket rows caret events final,
 Lifetime.legal ceiling ticket->Datatypes.length base<=cap->
 let initial:=HistoryPublication.initial base rich ticket rows caret in
 let survey:=ObservedSession.surveyFor supplied events in
 SessionHistory.Steps p limit cap ceiling initial events final->
 match IntentTrace.audit p ceiling refs themeOf survey 0 initial events with
 | Some fault=>IntentTrace.failure p limit cap ceiling refs themeOf survey 0 initial events final fault
 | None=>
    AuthorityTrace.boundVersions p limit cap ceiling (OwnerSurface.reader refs themeOf) survey
       base initial events final /\
    OwnerRead.all_versions p limit cap ceiling refs themeOf survey initial events final /\
    OwnerView.each p limit cap ceiling refs themeOf survey base initial events final /\
    TransferClosure.imports p limit cap ceiling (OwnerSurface.reader refs themeOf) survey
       base initial events final /\
    OwnerView.agrees refs themeOf survey (Datatypes.length events) final /\
    (forall h packet,rawAudit (IntentTrace.observed p survey 0 initial) h packet) /\
    forall pre a post,events=pre++a::post->
      exists s u,let rank:=Datatypes.length pre in
       SessionHistory.Steps p limit cap ceiling initial pre s /\
       SessionHistory.Step p limit cap ceiling s a u /\
       SessionHistory.Steps p limit cap ceiling u post final /\
       match IntentTrace.expected p ceiling refs themeOf survey rank s a with
       | None=>False
       | Some projected=>
          projected=IntentTrace.observed p survey (S rank) u /\
          IntentTrace.protected p survey rank s a u /\
          IntentTrace.imported p refs themeOf survey rank s a u /\
          forall h packet,rawAudit projected h packet
       end
 end.
Proof.
 split;[apply stream_result|]. split;[intros;apply version_result|].
 intros p limit cap ceiling refs themeOf supplied base rich ticket rows caret events final L C baseState survey T.
 pose proof (IntentTrace.from_open p limit cap ceiling refs themeOf supplied
   base rich ticket rows caret events final L C T) as K.
 cbv zeta in K. fold baseState survey in K.
 destruct (IntentTrace.audit _ _ _ _ _ _ _ _) as [fault|] eqn:A;[exact K|].
 destruct K as [D [Rows [Views [Transfers [Current Steps]]]]].
 refine (conj D (conj Rows (conj Views (conj Transfers (conj Current _))))). split;[intros;apply raw_result|].
 intros pre a post at_. destruct (Steps pre a post at_) as [s [u [U [V [W [Q [Kept Import]]]]]]].
 exists s,u. split;[exact U|]. split;[exact V|]. split;[exact W|].
 rewrite (proj1 (proj2 Q)). split;[reflexivity|]. split;[exact Kept|]. split;[exact Import|].
 intros;apply raw_result.
Qed.
Print Assumptions round_trip.
