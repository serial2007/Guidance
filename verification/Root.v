(* One execution has two observations: logical display objects and their
   independent byte records. Projecting either view retains every step,
   pointer, control operand, response and actual argument. *)
Require Import Timeline PairSlots Activation Contact Freeze Routing Opening Simplify Measured Generated NativeCodec Control Counted Decision PacketVerdict.
Require IntentTrace IntentTape HistoryPublication SessionHistory ObservedSession
        Lifetime SourceMarkup OwnerSurface RowGeometry OwnerRead AuthorityTrace OwnerView TransferClosure.
Require SemanticProgram SemanticProjection StructuralProgram StructuralRoute DisplayProjection OwnerReplay OwnerPath.
Require ViewProgram ViewFacts.
Module P:=SemanticProjection.
Module Rows:=DisplayProjection.
Definition Key:Type:=StructuralProgram.Grid.
Record NativeView := view {
 nativeRows:list SemanticProgram.ObservedRow;
 nativeText:EditRender.Text;
 pure:bool;
 containers:nat;
 nativeFrames:Worklist.Forest Key;
 settings:ViewProgram.Bag;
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
Definition Installed:Type:=(RowGeometry.Panel*list (option EditRender.Text))%type.
Definition Fields:Type:=(bool*EditRender.Text*Installed)%type.
Definition Display:Type:=(IntentTape.Sheet * option Fields)%type.
Definition fieldDec (a b:Fields):{a=b}+{a<>b}.
Proof. repeat decide equality. Defined.
Definition displayDec (a b:Display):{a=b}+{a<>b}.
Proof. decide equality;[apply option_dec,fieldDec|apply IntentTape.equality]. Defined.
Definition displayKey (x:Object):Display:=
 let u:=fst x in let d:=logical u in
 let fields:=if OwnerPath.equal (nativeText u) (P.nativeText d) then
    if Rows.valid d then
      option_map (fun q=>(pure u,nativeText u,(q,ViewProgram.values (settings u)))) (RowGeometry.inspect (geometry u))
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
 | Some x=>let u:=fst x in (pure u,nativeText u,(RowGeometry.installed (geometry u),ViewFacts.saved (settings u)))
 | None=>(false,[],([],[])) end.
Definition bound (goal:IntentTape.Sheet) (e:Execution Object):Display:=(goal,Some (reference e)).
Definition assigned (u:NativeView) goal mode raw panel:=
 pure u=mode /\ nativeText u=raw /\
 Rows.checked mode (surface u)=Some (raw,goal) /\
 RowGeometry.placed (geometry u) (fst panel) /\
 ViewProgram.values (settings u)=snd panel.
Lemma installed x goal mode raw panel:
 displayKey x=(goal,Some (mode,raw,panel)) ->assigned (fst x) goal mode raw panel.
Proof.
 unfold displayKey,assigned. cbv zeta. rewrite installedFrames.
 destruct (OwnerPath.equal _ _) eqn:Q;[|discriminate].
 destruct (Rows.valid _) eqn:V;[|discriminate].
 destruct (RowGeometry.inspect _) as [p|] eqn:G;[|discriminate].
 cbn [option_map]. inversion 1;subst. split;[reflexivity|]. split;[reflexivity|]. split.
 - apply OwnerReplay.equal_iff in Q. unfold Rows.checked,Rows.projection. now rewrite V,<-Q.
 - split;[exact (RowGeometry.recorded _ _ G)|reflexivity].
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
 destruct panel as [panel options]. cbn [fst snd].
 intros [M [T [P_ [[A [rs [U [L Q]]]] Settings]]]]. cbn [fst snd] in A,L,Settings.
 unfold Rows.checked,Rows.projection in P_. destruct (Rows.valid _) eqn:V;[|discriminate].
 injection P_ as E H.
 unfold displayKey. cbv zeta. rewrite installedFrames,V,T,E,M.
 assert (R:OwnerPath.equal raw raw=true) by (apply OwnerReplay.equal_iff;reflexivity).
 rewrite R,H,Settings. unfold RowGeometry.inspect. rewrite U,L,A.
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
 {k:nat|member k residualIds /\ ~sheetG k (bound goal e) (display e)}.
Proof.
 destruct (cover_all _ displayDec (bound goal e) (display e)) as [k [_ N]].
 { intro H. apply bad,physical_iff,H. }
 exists k. exact (conj (survives _ _ _ _ _ N) N).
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
Ltac operandsOf g options :=
 lazymatch g with
 | andb ?x ?y=>let l:=operandsOf x options in let r:=operandsOf y options in constr:(l++r)
 | StructuralProgram.sameGrids _ _ _=>constr:(StructuralProgram.layoutGate options g::[])
 | _=>constr:(g::[])
 end.
Definition checks (mode:bool) (a b:P.Surface) (options:bool):list bool.
Proof.
 let g:=eval cbv beta delta [P.nativeGate StructuralProgram.renderGate] in (P.nativeGate mode a b) in
 let gs:=operandsOf g options in exact gs.
Defined.
Fixpoint allTrue xs:=match xs with []=>true | h::t=>andb h (allTrue t) end.
Lemma faithful_gates mode a b options:
 allTrue (checks mode a b options)=andb options (P.nativeGate mode a b).
Proof.
 unfold checks,P.nativeGate,StructuralProgram.renderGate,StructuralProgram.layoutGate.
 cbn [app allTrue]. destruct options;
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
Lemma order_verified mode a b options:
 accepting (cone callPlan)=Some activePath /\
 Datatypes.length activePath=Datatypes.length (checks mode a b options) /\ sourceOrder=true.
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
Lemma sameBinding p plan r:
 readBinding p plan (cursorKey r)=
 option_map (fun z=>(convert (fst z),convert (snd z))) (readBinding p plan r).
Proof.
 unfold readBinding,cursorKey. cbn [now rest].
 destruct (onSite plan (now r));[|reflexivity].
 destruct (comparator p plan) as [op|],(rest r) as [|ev t];try reflexivity.
 destruct (args op) as [|_ [|a [|b [|c rest_]]]];try reflexivity.
 cbv zeta. destruct (scalar _ _ a) as [l|];[|reflexivity].
 destruct (scalar _ _ b) as [h|];[|reflexivity].
 cbn [captures sampleKey map]. rewrite !pointers.
 destruct (atPointer l (captures ev)),(atPointer h (captures ev));reflexivity.
Qed.

End Reinterpret.
(* The caller takes a single sample of the mode. Each emitted Boolean
   decision consumes that sample through its own SSA conversion path. *)
Lemma compiled_setting b:routed image capturedMode b=Some b.
Proof. destruct b;vm_compute;reflexivity. Qed.

(* The comparison of semantic rows and grids does not observe the
   installed renderer state. Invert its actual projection before using
   it as evidence about two display keys. *)
Definition recordedPanel (x:Object):=
 option_map (fun f:Fields=>fst (snd f)) (snd (displayKey x)).
Lemma projector x mode raw panel props:
 snd (displayKey x)=Some (mode,raw,(panel,props))->
 mode=pure (fst x) /\ raw=P.nativeText (surface (fst x)) /\
 panel=RowGeometry.installed (geometry (fst x)) /\
 props=ViewProgram.values (settings (fst x)).
Proof.
 unfold displayKey. cbv zeta. rewrite installedFrames.
 destruct (OwnerPath.equal _ _) eqn:X;[|discriminate].
 destruct (Rows.valid _);[|discriminate].
 destruct (RowGeometry.inspect _) as [p|] eqn:Y;[|discriminate].
 apply OwnerReplay.equal_iff in X.
 pose proof (proj1 (RowGeometry.recorded _ _ Y)) as Z.
 cbn [option_map snd]. injection 1 as <- <- <- <-. auto.
Qed.
Lemma recover_comparison (x y:Object):
 let a:=surface (fst x) in let b:=surface (fst y) in
 P.nativeGate (pure (fst x)) a b=true->
 ViewFacts.saved (settings (fst x))=ViewProgram.values (settings (fst y))->
 displayKey x=displayKey y \/
 pure (fst x)<>pure (fst y) \/ recordedPanel x<>recordedPanel y.
Proof.
 intros a b H Settings.
 destruct (decideBool (pure (fst x)) (pure (fst y))) as [M|N];[|now right;left].
 destruct (option_dec RowGeometry.equal (recordedPanel x) (recordedPanel y)) as [E|E].
 2:{ now right;right. }
 left. assert (V:fst (displayKey x)=fst (displayKey y)).
 { unfold displayKey;cbv zeta;cbn [fst];rewrite !installedFrames,<-M.
   apply (IntentTape.shared 0). exact (proj1 (P.gate_evidence _ _ _ _ H)). }
 assert (F:snd (displayKey x)=snd (displayKey y)).
 { unfold recordedPanel in E.
   destruct (snd (displayKey x)) as [[ [mode raw] [panel props] ]|] eqn:X,
            (snd (displayKey y)) as [[ [mode' raw'] [panel' props'] ]|] eqn:Y;
   try discriminate;[|reflexivity].
   destruct (projector _ _ _ _ _ X) as [U [R [_ C]]].
   destruct (projector _ _ _ _ _ Y) as [U' [R' [_ C']]].
   pose proof (proj1 (proj1 (P.native_gate_iff _ _ _) H)) as TextEq.
   unfold a,b in TextEq. rewrite ViewFacts.frozen in Settings.
   injection E as ->. now rewrite U,U',R,R',C,C',M,TextEq,Settings. }
 destruct (displayKey x),(displayKey y);cbn [fst snd] in V,F. now rewrite V,F.
Qed.

Definition sameView (x y:Object):=
 ViewProgram.compare ViewProgram.keys (settings (fst x)) (settings (fst y)).
Definition compareFields x y at_ hist :=
 let a:=surface (fst (x:Object)) in let b:=surface (fst (y:Object)) in
 let setting:=pure (fst x) in
 match routed image capturedMode setting with
 | None=>False
 | Some mode=>mode=setting /\ reachesAll image capturedMode mode /\
   ((ViewFacts.saved (settings (fst x))=ViewProgram.values (settings (fst y)) /\
     (forall paragraph,P.observedAs paragraph mode a b) /\
     (displayKey x=displayKey y \/
      setting<>pure (fst y) \/ recordedPanel x<>recordedPanel y)) \/
    (sourceOrder=true /\ exists k bit left right,
     firstFailure (checks mode a b (sameView x y)) activePath=Some (k,bit) /\
     checks mode a b (sameView x y)=left++false::right /\ allTrue left=true /\ LocalRead image at_ hist k bit))
 end.
Lemma diagnose x y at_ hist:
 runExpr image (cone callPlan) (directHistory image at_ hist)=Some true->
 compareFields x y at_ hist.
Proof.
 intros Eq. unfold compareFields. cbv zeta.
 rewrite compiled_setting. split;[reflexivity|]. split;[apply routes_exact,compiled_setting|].
 destruct (andb (sameView x y) (P.nativeGate (pure (fst x)) (surface (fst x)) (surface (fst y)))) eqn:K.
 - destruct (andb_proj _ _ K) as [View Gate]. clear K. rename Gate into K.
   left. split;[exact (proj1 (ViewFacts.matches _ _) View)|]. split;[intros paragraph;exact (P.gate_evidence _ _ _ _ K)|exact (recover_comparison _ _ K (proj1 (ViewFacts.matches _ _) View))].
 - right. destruct (order_verified (pure (fst x)) (surface (fst x)) (surface (fst y)) (sameView x y)) as [O [L Bound]].
   split;[exact Bound|].
   exact (first_wrong _ _ _ _ _ L (through_plan _ _ _ _ _ O Eq)
             (eq_trans (faithful_gates _ _ _ _) K)).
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
 Origin.traced (receiptOf (project abi e)) first /\
 advance image (suffix callPlan) first=Some last /\
 before=cursorKey Display displayKey first /\ after=cursorKey Display displayKey last /\
 match readBinding image callPlan first with
 | None=>readBinding image callPlan before=None
 | Some (x,y)=>readBinding image callPlan before=Some (displayKey x,displayKey y) /\
               compareFields x y at_ hist end.
Theorem comparison_projection e: compared e.
Proof.
 intros before after actual B A herePC hist Eq.
 split;[intros;now apply diagnose|]. unfold actual,display in B. rewrite common_entry,castSteps in B.
 destruct (advance image (prefix callPlan) _) as [first|] eqn:X;[|discriminate].
 injection B as <-. rewrite castSteps in A.
 destruct (advance image (suffix callPlan) _) as [last|] eqn:Y;[|discriminate].
 injection A as <-. exists first,last. split;[reflexivity|]. split;[exact (Origin.exact_origin _ _ X)|]. split;[exact Y|].
 split;[reflexivity|]. split;[reflexivity|]. rewrite sameBinding.
 destruct (readBinding image callPlan first) as [[x y]|];[|reflexivity].
 split;[reflexivity|now apply diagnose].
Qed.
(* For a concrete history, decide the original guarded formulas in
   derivation order. This does not assume that the set is empty, that
   a given history is reachable, or that any member holds in general. *)
Definition inspectSource D dec d e:
 {k:nat|member k residualIds /\ ~G D dec k d e} + {forall k,member k ids->G D dec k d e}.
Proof.
 destruct (openDecision D dec d e) as [ok|k Fail].
 - right. intros k _ Q M. exact ((proj1 (original_coverage _ _ _ _) ok) k Q M).
 - left. exists k. split.
   + destruct Fail as [Q [M _]]. exact (named _ _ _ M).
   + destruct Fail as [Q [M N]]. intro H. apply N. apply (H Q).
     apply (coversAll (summary D dec d (project abi e))). now left.
Defined.
(* If no successful trace exists, the result must expose a real
   unsynchronized prefix in the supplied stream, not just a content
   mismatch at the final observation. *)
Definition firstDivergence d e:=
 let a:=project abi (display e) in
 exists i k,prefixFailure image (initial (entryData (receiptOf a))) (chronology a) O i /\
    member k residualIds /\ ~sheetG k d (display e).
Lemma no_return d e:controlPossible=false -> firstDivergence d e.
Proof.
 intro N. destruct (writer_coverage _ displayDec d (display e)) as [[b V]|F].
 2:{ destruct F as [j [k [P [_ Fail]]]]. exists j,k.
     exact (conj P (conj (survives _ _ _ _ _ Fail) Fail)). }
 pose proof (actualTrace _ _ _ _ _ V) as T.
 pose proof (synchronized_path _ _ _ _ T) as Y.
 assert (E:evaluates image (initial (entryData (receiptOf (project abi (display e))))) b).
 { apply (proj2 (faithful Display _ _ _)). eexists;exact Y. }
 pose proof (Progress.initial_live _ _ _ E (small (count image))) as H.
 unfold controlPossible in N. congruence.
Qed.
Definition discrepancy d e :=(exists k,member k residualIds /\ ~sheetG k d (display e)) /\
 compared e /\ (controlPossible=false->firstDivergence d e).
Definition measured e p:=attach abi measuredSites (data e) p.
Definition byteFault d e p :=
 exists k,member k residualIds /\ ~member k (witnesses p d) /\
  ~G ByteString wire_dec k d (measured e p) /\
  forall reading,member (k,reading) (signals p d)->
    exists P Q,member (k,P) (frontier (sourceProof image callPlan abi ByteString wire_dec d
                   (project abi (measured e p)))) /\
    Reduced (Signals.decided reading=true) P Q /\ ~Q.
Lemma remaining_fault d e p k:
 ~G ByteString wire_dec k d (measured e p)->byteFault d e p.
Proof.
 intro H. exists k. split;[exact (survives _ _ _ _ _ H)|].
 split;[intro V;exact (H (derived p d k V (data e)))|].
 split;[exact H|]. intros reading V.
 destruct (reduction p d (data e) k reading V) as [P [Q [M [R A]]]].
 exists P,Q. split;[exact M|]. split;[exact R|].
 intro U. apply H. exact (proj2 A U).
Qed.
(* An accepted packet must describe the same two operand occurrences
   in the byte and display projections. Neither the document values nor
   equality of the two compared operands is required to find the pair. *)
Definition actualComparison e p :=
 exists l h first x y,comparisons p=(l,h)::[] /\
   advance image (prefix callPlan) (start (receiptOf (project abi e)))=Some first /\
   readBinding image callPlan first=Some (x,y) /\
   snd x=bytes l /\ snd y=bytes h /\
   advance image (prefix callPlan) (start (receiptOf (project abi (display e))))=
     Some (cursorKey Display displayKey first) /\
   readBinding image callPlan (cursorKey Display displayKey first)=Some (displayKey x,displayKey y).
Lemma both_operands e p w r:
 partsAgree abi measuredSites (data e) w r p=true->actualComparison e p.
Proof.
 intro K. unfold partsAgree in K. destruct (andb_proj _ _ K) as [_ M].
 change (matchesCall image callPlan (receiptOf (project abi (data e))) p=true) in M.
 destruct (call_values _ _ _ _ M) as [l [h [before [C [T Q]]]]].
 unfold data in T. rewrite common_entry,castSteps in T.
 destruct (advance image _ _) as [first|] eqn:A;[|discriminate].
 injection T as <-. rewrite sameBinding in Q.
 destruct (readBinding image callPlan first) as [[x y]|] eqn:B;[|discriminate].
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
         destruct (capture_missing (bytes (entry_ w)) p (data e) N) as [k [_ F]]. exact (remaining_fault _ _ _ k F). }
     destruct (inspectSource ByteString wire_dec (bytes (entry_ w)) (measured e p)) as [[k Fail]|marks].
     { left. exact (remaining_fault _ _ _ k (proj2 Fail)). }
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
       intro d. destruct (invalid_writer p Audited d (data e)) as [k [_ T]]. exact (remaining_fault _ _ _ k T). }
   pose proof (diagnoseObserved p N) as D. unfold diagnosed in D.
   unfold byteEvidence. destruct (pair p abi measuredSites) as [[w r]|].
   + left. destruct (D (data e)) as [k [_ H]]. exact (remaining_fault _ _ _ k H).
   + intro d. destruct (D d (data e)) as [k [_ H]]. exact (remaining_fault _ _ _ k H).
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
 destruct (writer_coverage _ displayDec target (display e)) as [H|[i [k [_ [_ W]]]]].
 2:{ left. split;[|split;[apply comparison_projection|apply no_return]].
     exists k. exact (conj (survives _ _ _ _ _ W) W). }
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
 let panel:=(RowGeometry.installed (geometry u),ViewFacts.saved (settings u)) in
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
Lemma slotsAt q ptr xs:
 atPointer ptr (joinedSlots q xs)=
 option_map (fun o=>(displayKey o,option_map displayKey (lookupQt ptr (objects q)))) (atPointer ptr xs).
Proof.
 induction xs as [|[p o] t IH];[reflexivity|].
 unfold joinedSlots in *. cbn [map fst snd atPointer].
 destruct (Z.eqb p ptr) eqn:E;[|exact IH].
 apply address_equal in E. now subst.
Qed.
(* A discharge across neighbours is only valid for the original joined
   observation. It makes no assertion about an isolated replay copy. *)
Definition calledThrough {D} (r:InvocationPair D) :=
 spanEnd (spanEnd (spanEnd (spanEnd 0 (lead r)) (body (encodeCall r))) (between r))
   (body (decodeCall r)).
Lemma sample_past {D} (xs ys:list (Step D)) ptr offset:
 Correspondence.sample (map emit (xs++ys)) (Datatypes.length xs+offset) ptr=
 Correspondence.sample (map emit ys) offset ptr.
Proof. induction xs;[reflexivity|apply IHxs]. Qed.
Lemma first_post {D} (r:InvocationPair D) ptr:
 Correspondence.sample (logData (receiptOf r)) (calledThrough r) ptr=
 Correspondence.sample (map emit (suffixSteps r)) 0 ptr.
Proof.
 unfold calledThrough,spanEnd,receiptOf,chronology. cbn [logData Nat.add].
 assert (assoc:forall a b c,(a+b)+c=a+(b+c)) by (induction a;intros;cbn;congruence).
 rewrite !assoc. rewrite !sample_past.
 assert (end_:forall n,n=n+0) by (induction n;cbn;congruence).
 rewrite (end_ (Datatypes.length (body (decodeCall r)))) at 1.
 now rewrite sample_past.
Qed.
Lemma stored_lookup xs ptr:
 lookupQt ptr (map (fun z=>(fst z,option_map stored (snd z))) xs)=
 option_map stored (lookupQt ptr xs).
Proof.
 induction xs as [|[a b] t IH];[reflexivity|].
 cbn [map lookupQt fst snd]. destruct (Z.eqb ptr a);auto.
Qed.
Lemma world_after a:forall q,
 terminal (worldMap Duplex stored q) (joinHistory q a)=
 worldMap Duplex stored (terminal q a).
Proof.
 induction a;intro q;[reflexivity|apply IHa].
Qed.
Lemma output_copy layout e f:outputField (observed (project layout (joint e)))=Some f->
 exists d,bytes f=paired d.
Proof.
 unfold joint,project,evidence.
 cbn [monitor observed]. destruct (monitor e) as [m|];[|discriminate].
 cbn [option_map measuresMap outputField]. destruct (outputField m);[|discriminate].
 intro R;injection R as <-;eexists;reflexivity.
Qed.
Lemma following_read layout e ptr d:
 let a:=project layout (joint e) in
 Correspondence.sample (map emit (suffixSteps a)) 0 ptr=Some (paired d)->
 lookupQt ptr (objects (terminal (incoming (decoder (joint e))) (actions (decoder (joint e)))))=
 Some (paired d).
Proof.
 cbv zeta. unfold project,joint. cbn [suffixSteps decoder teardown joinedActivation actions incoming].
 rewrite world_after. cbn [worldMap objects]. rewrite stored_lookup.
 destruct (teardown e) as [|x t];[discriminate|].
 cbn [joinHistory map projectStep emit modelView captures joinOne copyView Correspondence.sample].
 rewrite slotsAt. destruct (atPointer ptr _) as [w|];[|discriminate].
 destruct (lookupQt _ _) as [v|];cbn [option_map stored paired]; try discriminate. intro H. injection H as A B. unfold stored,paired. now rewrite B.
Qed.
Lemma post_read plan layout e:
 let a:=project layout (joint e) in
 let port:=reader layout in
 let call:=decodeCall a in
 let fields:=outputField (observed a) in
 binds (documentArgument port) (slotsAfter port (argumentsAtEntry call) (returnedAddress call))
   fields (calledThrough a) (returns port) (returnSite call)=true->
 native plan Duplex (receiptOf a) (nativeBinding plan a)=unpack fields->
 unpack fields=nativeOutput layout a.
Proof.
 intros a port_ invocation_ fields. unfold binds.
 destruct (argument _ _) as [ptr|] eqn:Addr;[|discriminate].
 unfold fields. destruct (outputField (observed a)) as [f|] eqn:F;[|discriminate].
 destruct (returnSite invocation_) as [n|] eqn:Done;[|discriminate].
 destruct (complete f) eqn:Complete;[|discriminate].
 cbn [andb]. intro H. apply andb_proj in H as [P H]. apply andb_proj in H as [N _].
 apply same_yes in P,N.
 unfold native,nativeBinding. rewrite F. cbn [unpack recording site operandId occurrence address]. rewrite Complete.
 destruct (andb (I.eqb (decodedPC plan) (decodedPC plan)) (I.eqb (decodedReg plan) (decodedReg plan)));[|discriminate]. cbn [observe]. rewrite <-P,<-N,first_post.
 destruct (output_copy layout e f F) as [d R]. rewrite R.
 intro Q. symmetry. unfold a. rewrite (proj2 (boundaries layout (joint e))).
 unfold finalObject,exitObject,readObject. change (normalExit (decoder (joint e))) with (returnSite invocation_).
 rewrite Done. change (operandsAtCall (decoder (joint e))) with (argumentsAtEntry invocation_).
 change (resultAddress (decoder (joint e))) with (returnedAddress invocation_).
 unfold port_ in Addr. rewrite Addr. now apply (following_read layout).
Qed.
(* Specialize only after recording the unmodified sourceProof. Include
   the real dynamic clock in each inference, not its presence as a label. *)
Ltac use_prior :=
 let H:=fresh "prior" in intro H;
 repeat lazymatch goal with
 | |-restricted ?a _=>
   let L:=fresh "guard" in intro L;specialize (H L)
 end;
 lazymatch type of H with
 | native ?plan Duplex (receiptOf (project ?layout (joint ?e))) _ = _ =>
   exact (post_read plan layout e ltac:(assumption) H)
 end.
Ltac reduce_dependencies :=
 lazymatch goal with
 | |-Dependencies []=>exact completeList
 | |-Dependencies ((?i,?A)::(?j,?B)::?tail)=>
   first [refine (via i j A B _ _);[solve [use_prior]|]|refine (leave _ _)];
   reduce_dependencies
 | |-Dependencies (_::_)=>refine (leave _ _);reduce_dependencies
 end.
Section PairedAudit.
Variable d:Display.
Variable e:Execution Object.
Definition checkedPair:=summary Duplex duplexDec (paired d) (project abi (joint e)).
Definition reducedPair:Dependencies (openLeaves checkedPair).
Proof.
 let leaves:=eval lazy beta iota zeta delta
   [openLeaves checkedPair summary postpone establish finished] in (openLeaves checkedPair) in
 change (Dependencies leaves);reduce_dependencies.
Defined.
Definition pairIds:=Eval lazy in (map (@fst nat Prop) (independentLeaves reducedPair)).
Definition pairEdges:=Eval lazy in (impliedLeaves reducedPair).
End PairedAudit.
Set Printing Width 50000000.
Set Printing Depth 10000.
Eval lazy in pairEdges.

Lemma pair_audit_scope d e:
 (exists k,member k pairIds /\ ~G Duplex duplexDec k (paired d) (joint e)) \/
 satisfies (independentLeaves (reducedPair d e)).
Proof.
 destruct (openDecision Duplex duplexDec (paired d) (joint e)) as [Ok|k F].
 - right. exact (proj2 (dependency_iff _ (reducedPair d e)) Ok).
 - left. destruct (reassign (reducedPair d e) k F) as [j [Q [M N]]].
   exists j. split;[exact (named _ _ _ M)|].
   intros C. apply N. apply (C Q). apply (coversAll (checkedPair d e)).
   left. now apply (retained (reducedPair d e)).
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
 Correspondence.measured (inputReg plan) (advance p (sampled plan) (start r)).
Lemma entrance p plan d (r:Run Duplex):
 Replay.output p plan Duplex duplexDec d r=Some d->
 observe r (readInput p plan r)=Some d.
Proof.
 unfold Replay.output,encode,matchInput,readInput,source.
 destruct (advance p (sampled plan) _) as [u|] eqn:U;[|discriminate].
 rewrite (observe_measured _ _ _ (alignedAll _ _ _ _ _ (originAligned r) U)).
 destruct (observeAt _ _) as [x|];[|discriminate].
 destruct (duplexDec d x);[congruence|discriminate].
Qed.
Lemma rawOperands {D} p plan dec d (r:Run D):
 satisfies (frontier (proofPlan p plan D dec d r))->
 exists c i l h,advance p (prefix plan) (start r)=Some c /\
 comparator p plan=Some i /\ operandData (now c) i=Some (l,h) /\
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
 destruct (readBinding p plan c) as [[x y]|] eqn:E;[|discriminate].
 unfold reduceEquality,relay in K. apply parts in K. destruct K as [P R].
 apply parts in R. destruct R as [Q _].
 pose proof (discharge _ P) as X. pose proof (discharge _ Q) as Y.
 cbn [frozen inspected otherwise fst snd] in X,Y.
 injection X as <-. injection Y as <-.
 unfold readBinding in E. cbv zeta in E.
 destruct (onSite _ _) eqn:Here;[|discriminate].
 destruct (comparator p plan) as [i|] eqn:F;[|discriminate].
 destruct (rest c) as [|ev t] eqn:A;[discriminate|].
 destruct (args i) as [|a [|b [|u [|v tail]]]] eqn:J;try discriminate.
 destruct (scalar _ _ b) as [l|] eqn:L;[|discriminate].
 destruct (scalar _ _ u) as [h|] eqn:H;[|discriminate].
 exists c,i,l,h. split;[exact C|]. split;[reflexivity|]. split.
 - unfold operandData. rewrite J. cbv zeta. now rewrite L,H.
 - pose proof (alignedAll _ _ _ _ _ (originAligned r) C) as B.
   assert (G:forall ptr,Correspondence.sample (logData r) (Datatypes.length (past c)) ptr=
          atPointer ptr (captures ev)).
   { intro ptr. specialize (B O ptr).
     assert (add:forall n,n+0=n) by (induction n;cbn;congruence).
     rewrite add,A in B. exact B. }
   rewrite !G. destruct (atPointer l _),(atPointer h _);split;congruence.
Qed.
Lemma marks xs:forall ptr q,
 map ABITrace.mark (map (projectStep ptr) (joinHistory q xs))=map ABITrace.outerMark xs.
Proof.
 induction xs as [|a t IH];intros ptr q;[reflexivity|].
 cbn [joinHistory map]. now rewrite IH.
Qed.
Lemma measuredSteps h:
 map ABITrace.mark (chronology (project abi (joint (nativeRun h))))=
 map ABITrace.outerMark (records h).
Proof.
 pose proof (proj1 (recovered abi (encodeSite measuredSites) (decodeSite measuredSites) h)) as F.
 fold (nativeRun h) in F. rewrite <-F.
 unfold joint,project,chronology.
 cbn [setup transport teardown encoder decoder lead body between suffixSteps encodeCall
      decodeCall projectCall joinedActivation actions].
 rewrite !map_append,!marks;reflexivity.
Qed.
Lemma jointInput e:
 initialObject abi (joint e)=option_map stored (initialObject abi e).
Proof.
 unfold initialObject,entryObject,readObject.
 cbn [joint encoder operandsAtCall joinedActivation incoming objects worldMap].
 destruct (argument _ _);[apply stored_lookup|reflexivity].
Qed.
Definition receivedAt h ptr d:=
 let a:=encoder (nativeRun h) in
 argument (operandsAtCall a) (documentArgument (writer abi))=Some ptr /\
 exists obj,lookupQt ptr (objects (incoming a))=Some obj /\ displayKey obj=d.
Lemma entry_contact h d c n ptr b:
 let e:=joint (nativeRun h) in let r:=receiptOf (project abi e) in
 initialObject abi e=Some (paired d)->
 synchronized image (initial (entryData r)) (chronology (project abi e)) b->
 advance image (prefix callPlan) (start r)=Some c->
 readInput image callPlan r=Some (n,ptr)->
 receivedAt h ptr d.
Proof.
 intros e r I S H Input. pose proof (ABITrace.initialMark image (project abi e) b S) as A.
 destruct (ABITrace.measured_input _ _ _ _ A H) as [t [q [E K]]].
 unfold readInput,r in Input. rewrite E in Input. injection Input as -> ->.
 unfold e in K,I. rewrite measuredSteps in K. rewrite jointInput in I.
 destruct (initialObject abi (nativeRun h)) as [obj|] eqn:O;[|discriminate].
 assert (B:initialObject abi (nativeRun h)<>None) by congruence.
 pose proof (ABITrace.encoder_word h ptr K B) as Word. fold (nativeRun h) in Word.
 unfold receivedAt. split;[exact Word|]. exists obj.
 unfold initialObject,entryObject,readObject in O. rewrite Word in O.
 split;[exact O|]. cbn [option_map stored paired] in I. now injection I.
Qed.
Definition actualClock:=Eval vm_compute in
 ActivationFlow.stamps image callerExtent (sampled callPlan) 0%uint63 0.
Definition tick:=match actualClock with Some (_,n)=>Some n | None=>None end.
Lemma clock_position {D} (a:Run D) f:
 advance image (sampled callPlan) (start a)=Some f->
 tick=Some (Datatypes.length (past f)).
Proof.
 assert (X:exists c n,ActivationFlow.stamps image callerExtent (sampled callPlan)
                            0%uint63 0=Some (c,n) /\ tick=Some n).
 { do 2 eexists. split;reflexivity. }
 intros A. destruct X as [c [n [X Y]]].
 exact (eq_trans Y (f_equal (@Some nat) (eq_sym (proj2 (proj2
     (ActivationFlow.clock_ticks image callerExtent _ (start a) f _ _ eq_refl X A)))))).
Qed.
Definition liveWord h:=
 argument (operandsAtCall (encoder (nativeRun h))) (documentArgument (writer abi)).
Definition sampledAt h n ptr:=
 match readAt (originWorld h) (records h) n ptr with
 | Some (Some o,v)=>Some (displayKey o,option_map displayKey v)
 | _=>None end.
Lemma temporal h n ptr:
 Correspondence.sample (logData (joinedRun (nativeRun h))) n ptr=sampledAt h n ptr.
Proof.
 rewrite continuum. unfold sampledAt. generalize (originWorld h) (records h).
 intros q xs. revert q n. induction xs as [|x t IH];intros q [|n];cbn [readAt];try reflexivity.
 2:{ exact (IH (successor x) n). }
 unfold pool. cbn [joinHistory map Correspondence.sample projectStep emit modelView captures joinOne copyView].
 rewrite slotsAt. destruct (atPointer ptr _);reflexivity.
Qed.
Definition nativeRead h:=
 match tick,liveWord h with
 | Some n,Some ptr=>sampledAt h n ptr
 | _,_=>None end.
Lemma actual_source h c:
 let e:=joint (nativeRun h) in
 let a:=project abi e in let r:=receiptOf a in
 syncPoint image a=None->
 nativeInput abi a<>None->
 advance image (prefix callPlan) (start r)=Some c->
 source image callPlan Duplex r=nativeRead h.
Proof.
 intros e a r S I V. unfold syncPoint in S.
 destruct (lockstep _ _ _ _ S) as [b A].
 destruct (ABITrace.measured_input _ _ _ _ (ABITrace.initialMark _ a _ A) V) as [n [q [M O]]].
 assert (N:initialObject abi (nativeRun h)<>None).
 { change (initialObject abi e<>None) in I. unfold e in I. rewrite jointInput in I.
   intros B. rewrite B in I. contradiction. }
 unfold a,e in O. rewrite measuredSteps in O.
 pose proof (ABITrace.encoder_word _ _ O N) as W.
 change (liveWord h=Some q) in W.
 unfold source. unfold r in *. destruct (advance image (sampled _) _) as [f|] eqn:F;[|discriminate].
 assert (J:tick=Some n).
 { rewrite (clock_position _ _ F). unfold Correspondence.measured in M.
   destruct (lookup _ _) as [v|];[|discriminate].
   destruct (defined v);[|discriminate]. injection M as <- _. reflexivity. }
 unfold nativeRead. rewrite J,W. rewrite <- (observe_measured _ _ _ (alignedAll _ _ _ _ _ (originAligned _) F)).
 rewrite M. exact (temporal h n q).
Qed.
Eval lazy in tick.
Definition fromRecords h n:option (Duplex*Duplex):=
 let xs:=map ABITrace.outerMark (records h) in
 match Capture.nth xs n,Capture.nth xs (S n) with
 | Some (site,_),Some (entered,_::left_::right_::[])=>
   if andb (same nat_dec site (compareSite measuredSites))
           (same nat_dec entered (small (calleeStart capturedMode))) then
    match sampledAt h n left_,sampledAt h n right_ with
    | Some l,Some r=>Some (l,r)
    | _,_=>None end
   else None
 | _,_=>None end.
Definition comparisonRead h :=
 let r:=joinedRun (nativeRun h) in
 match advance image (prefix callPlan) (start r) with
 | None=>None
 | Some c=>fromRecords h (Datatypes.length (past c)) end.
Lemma two_words {A} (xs:list A) l r t:
 Capture.nth (xs++l::r::t) (Datatypes.length xs)=Some l /\
 Capture.nth (xs++l::r::t) (S (Datatypes.length xs))=Some r.
Proof. induction xs;[now split|exact IHxs]. Qed.
Lemma pairedAt h n l r:AtCall (map ABITrace.outerMark (records h)) n l r->
 fromRecords h n=match sampledAt h n l,sampledAt h n r with
   | Some a,Some b=>Some (a,b)|_,_=>None end.
Proof.
 intros [pre [self [caller [post [<- Tape]]]]].
 unfold fromRecords. rewrite Tape.
 rewrite (proj1 (two_words _ _ _ _)),(proj2 (two_words _ _ _ _)).
 unfold same. destruct (nat_dec _ _);[|contradiction].
 destruct (nat_dec _ _);[reflexivity|contradiction].
Qed.
Lemma readBoth {D} p plan (r:Run D) c i l u:
 advance p (prefix plan) (start r)=Some c->
 comparator p plan=Some i->operandData (now c) i=Some (l,u)->
 present (readBinding p plan c)=true->
 readBinding p plan c=
 match Correspondence.sample (logData r) (Datatypes.length (past c)) l,
       Correspondence.sample (logData r) (Datatypes.length (past c)) u with
 | Some a,Some b=>Some (a,b)|_,_=>None end.
Proof.
 intros A F O. unfold readBinding. cbv zeta. rewrite F.
 destruct (onSite _ _) eqn:At;[|discriminate].
 destruct (rest c) as [|ev t] eqn:T;[discriminate|].
 unfold operandData in O. destruct (args i) as [|a [|b [|d [|z tail]]]];try discriminate.
 cbv zeta in O. destruct (scalar _ _ b);[|discriminate]. destruct (scalar _ _ d);[|discriminate]. injection O as <- <-.
 pose proof (alignedAll _ _ _ _ _ (originAligned r) A) as S_.
 assert (V:forall ptr,Correspondence.sample (logData r) (Datatypes.length (past c)) ptr=
                    atPointer ptr (captures ev)).
 { intro ptr. specialize (S_ 0 ptr).
   assert (E:forall k,k+0=k) by (induction k;cbn;congruence).
   rewrite E,T in S_. exact S_. }
 rewrite !V. intros;reflexivity.
Qed.
Lemma actual_pair h c:
 let a:=project abi (joint (nativeRun h)) in
 let r:=receiptOf a in
 syncPoint image a=None->
 advance image (prefix callPlan) (start r)=Some c->
 present (readBinding image callPlan c)=true->
 readBinding image callPlan c=comparisonRead h.
Proof.
 intros a r S A H. unfold syncPoint in S.
 destruct (lockstep _ _ _ _ S) as [b K].
 destruct (comparison_words _ _ _ _ (ABITrace.initialMark image a b K) A)
    as [op [l [u [F [Q Entered]]]]].
 rewrite (readBoth _ _ _ _ _ _ _ A F Q H).
 unfold comparisonRead. change (joinedRun (nativeRun h)) with r. rewrite A.
 unfold a in Entered. rewrite measuredSteps in Entered. rewrite (pairedAt _ _ _ _ Entered).
 change r with (joinedRun (nativeRun h)). now rewrite !temporal.
Qed.

Module Live.
Definition Readings:=(option Duplex*option Duplex)%type.
Definition holds (r:Readings):=bindValue duplexDec (fst r) (snd r).
Lemma inspect_readings x y:
 holds (x,y)=true<->exists a,x=Some a /\ y=Some a.
Proof.
 unfold holds,bindValue,same. cbn [fst snd].
 destruct x as [u|],y as [v|];try solve [split;[discriminate|intros [a [H V]];congruence]].
 destruct (duplexDec u v) as [->|N];split;try discriminate;
 try solve [intros [a [X Y]];congruence|intros;exists v;auto].
Qed.
Lemma ingress_value h d c:
 let a:=project abi (joint (nativeRun h)) in
 let r:=receiptOf a in
 syncPoint image a=None->
 nativeInput abi a<>None->
 advance image (prefix callPlan) (start r)=Some c->
 (matchInput image callPlan Duplex duplexDec d r=true <->
   holds (Some d,nativeRead h)=true).
Proof.
 intros a r I B E. unfold matchInput,r,a. rewrite (actual_source h _ I B E).
 destruct (nativeRead h);reflexivity.
Qed.
Lemma previous_value h d c:
 let a:=project abi (joint (nativeRun h)) in
 let r:=receiptOf a in
 syncPoint image a=None->
 advance image (prefix callPlan) (start r)=Some c->
 present (readBinding image callPlan c)=true->
 (Some d=Some (fst (otherwise (d,d) (readBinding image callPlan c))) <->
   holds (Some d,option_map fst (comparisonRead h))=true).
Proof.
 intros a r I E B. rewrite <-(actual_pair h c I E B).
 destruct (readBinding _ _ _) as [[x y]|];[|discriminate].
 rewrite inspect_readings. cbn [otherwise fst option_map]. split.
 - intros V. exists x;auto.
 - intros [z [A C]]. congruence.
Qed.
Lemma final_value h d c:
 let a:=project abi (joint (nativeRun h)) in
 let r:=receiptOf a in
 syncPoint image a=None->
 advance image (prefix callPlan) (start r)=Some c->
 present (readBinding image callPlan c)=true->
 (Some (fst (otherwise (d,d) (readBinding image callPlan c)))=
  Some (snd (otherwise (d,d) (readBinding image callPlan c))) <->
  holds (option_map fst (comparisonRead h),option_map snd (comparisonRead h))=true).
Proof.
 intros a r I E B. rewrite <-(actual_pair h c I E B).
 destruct (readBinding _ _ _) as [[x y]|];[|discriminate].
 rewrite inspect_readings. cbn [otherwise fst snd option_map]. split.
 - intros V. exists y;auto.
 - intros [z [A C]]. congruence.
Qed.
(* Generate a Boolean for precisely the antecedents of each leaf.
   An inactive path is reported separately and never counted as a
   successful reading. No input values are used by the derivation. *)
Record Evaluated (r P Q:Prop) (active:bool):Prop:=evaluate {
 substitution:Reduced r P Q;
 gating:P <-> (active=true -> r)
}.
Arguments evaluate {r P Q active}.
Arguments substitution {r P Q active}.
Arguments gating {r P Q active}.
Lemma checkStep_ (r A P Q:Prop) g b:
 (A<->g=true)->(A->Evaluated r P Q b)->
 Evaluated r (A->P) (A->Q) (andb g b).
Proof.
 intros G H. apply evaluate.
 - apply retainCondition. intro K;exact (substitution (H K)).
 - split.
   + intros B C. destruct (andb_proj _ _ C) as [L T]. apply G in L.
     exact (proj1 (gating (H L)) (B L) T).
   + intros B C. apply (proj2 (gating (H C))). intros K.
     apply B. now rewrite (proj1 G C),K.
Qed.
Definition positive (v:option bool):=match v with Some true=>true|_=>false end.
Lemma truth v:v=Some true<->positive v=true.
Proof. destruct v as [[|]|];split;congruence || discriminate || reflexivity. Qed.
Lemma checkEnd {A:Type} (a b:A) r:(a=b<->r)->Evaluated r (a=b) r true.
Proof.
 intros E. apply evaluate;[now apply replaceEquality|]. split.
 - intros F _. now apply E.
 - intros H. apply E. now apply H.
Qed.
Ltac enable :=
 repeat lazymatch goal with
 | |-Evaluated _ (restricted ?a ?P) _ _=>
     refine (checkStep_ _ (a=true) P _ a _ (iff_refl _) _);intro
 | |-Evaluated _ (?v=Some true->?P) _ _=>
     refine (checkStep_ _ (v=Some true) P _ _ _ (truth v) _);intro
 end;
 refine (checkEnd _ _ _ _);fold callPlan in *.
Definition Entry:=(nat*(Readings*bool))%type.
Record Reads (xs:list Formula):=readings {
  positions:list Entry;
  exact_terms:forall k q b,member (k,(q,b)) positions->
    exists P Q,member (k,P) xs /\ Evaluated (holds q=true) P Q b
}.
Arguments readings {xs}.
Arguments positions {xs}.
Arguments exact_terms {xs}.
Definition none:Reads [].
Proof. refine (readings [] _);intros k q b []. Defined.
Definition skip {xs} f (rest:Reads xs):Reads (f::xs).
Proof.
 refine (readings (positions rest) _). intros k q b H.
 destruct (exact_terms rest _ _ _ H) as [P [Q [A C]]].
 exists P,Q. split;[now right|exact C].
Defined.
Definition present_ {xs} k P Q q b (H:Evaluated (holds q=true) P Q b) (rest:Reads xs):
 Reads ((k,P)::xs).
Proof.
 refine (readings ((k,(q,b))::positions rest) _).
 intros i r g [I|I].
 - injection I as -> -> ->. exists P,Q. split;[now left|exact H].
 - destruct (exact_terms rest _ _ _ I) as [X [Y [A B]]].
   exists X,Y. split;[now right|exact B].
Defined.
Ltac select h d :=
 lazymatch goal with
 | |-Reads []=>exact none
 | |-Reads ((?k,?Q)::?more)=>
   let test:=atomic_part Q in
   first [
    lazymatch test with
    | matchInput _ _ _ _ _ _=true=>
       refine (present_ k Q _ (Some d,nativeRead h) _ _ _);
       [enable;
        lazymatch goal with
        | L:present (readBinding _ _ ?c)=true,
          H:bindValue _ (nativeInput _ _) _=true|-_=>
          refine (ingress_value h d c _ _ _);
          [unify_log|let E:=fresh "missing" in intro E;rewrite E in H;discriminate|cbn [prefix callPlan];step_path]
        end|]
    | Some _=Some _=>
       refine (present_ k Q _ (Some d,option_map fst (comparisonRead h)) _ _ _);
       [enable;
        lazymatch goal with
        | L:present (readBinding _ _ ?c)=true|-_=>
          refine (previous_value h d c _ _ L);[unify_log|cbn [prefix callPlan];step_path]
        end|]
    | runExpr _ _ _=Some true -> _=>
       refine (present_ k Q _ (option_map fst (comparisonRead h),option_map snd (comparisonRead h)) _ _ _);
       [enable;
        lazymatch goal with
        | L:present (readBinding _ _ ?c)=true|-_=>
          refine (final_value h d c _ _ L);[unify_log|cbn [prefix callPlan];step_path]
        end|]
    end |refine (skip _ _)];
   select h d
 end.
Local Opaque joint nativeRun project image receiptOf initial start.
Section Trace.
Variable h:Stream Object.
Variable d:Display.
Definition reduction:Reads (openLeaves (checkedPair d (nativeRun h))).
Proof.
 let leaves:=eval lazy beta iota zeta delta
  [openLeaves checkedPair summary postpone establish finished] in
  (openLeaves (checkedPair d (nativeRun h))) in
 change (Reads leaves);select h (paired d).
Defined.
Definition exposed:=Eval lazy beta iota zeta delta [positions reduction skip present_ none] in
 positions reduction.
Definition observedIds:=Eval lazy beta iota zeta delta [exposed map fst] in
 map (@fst nat (Readings*bool)) exposed.
End Trace.
Eval lazy in observedIds.
(* A failure in the old formula yields a failed read of the same native
   occurrence, with the original guard still enabled. The converse is
   restricted to the same guards, not just any unequal packet fields. *)
(* Distinguish failed collection from a disagreement of two independently
   observed physical documents. Never promote a missing reading to success. *)
Definition faithfulReading x:=
 exists d,x=Some (paired d) /\ present (snd d)=true.
Definition realDifference q:=
 exists x y,fst q=Some (paired x) /\ snd q=Some (paired y) /\
  x<>y /\ present (snd x)=true /\ present (snd y)=true.
Definition complete x:{faithfulReading x}+{~faithfulReading x}.
Proof.
 destruct x as [[a [b|]]|];try (right;intros [d [F _]];discriminate).
 destruct (displayDec a b) as [->|N].
 - destruct (present (snd b)) eqn:K.
   + left;exists b;auto.
   + right;intros [d [F R]]. unfold paired in F. injection F as -> _. congruence.
 - right;intros [d [F _]]. unfold paired in F. congruence.
Defined.
Lemma distinguish q:holds q=false->faithfulReading (fst q)->faithfulReading (snd q)->
 realDifference q.
Proof.
 intros H [a [L A]] [b [R B]]. exists a,b.
 split;[exact L|]. split;[exact R|]. split;[|now split].
 intro E. subst b. unfold holds in H. rewrite L,R in H.
 unfold bindValue,same in H. destruct (duplexDec _ _) in H;congruence.
Qed.
Inductive Finding:=Inactive|Consistent|CaptureFault|Different.
Definition decide q b:=
 if b:bool then
   if complete (fst q) then
     if complete (snd q) then if holds q then Consistent else Different
     else CaptureFault
   else CaptureFault
 else Inactive.
Definition classified h d k q b:=
 let goal:=G Duplex duplexDec k (paired d) (joint (nativeRun h)) in
 match decide q b with
 | Inactive=>b=false /\ goal
 | Consistent=>b=true /\ holds q=true /\ goal /\
               faithfulReading (fst q) /\ faithfulReading (snd q)
 | CaptureFault=>b=true /\ (goal<->holds q=true) /\
               (~faithfulReading (fst q) \/ ~faithfulReading (snd q))
 | Different=>b=true /\ ~goal /\ realDifference q
 end.
Definition exact h d:=
 forall k q b,member (k,(q,b)) (exposed h d)->classified h d k q b.
Lemma evaluate_all h d:exact h d.
Proof.
 intros k q b M. destruct (exact_terms (reduction h d) k q b M) as [P [Q [L E]]].
 assert (A:member (k,P) (frontier (sourceProof image callPlan abi Duplex duplexDec
                                          (paired d) (project abi (joint (nativeRun h)))))).
 { apply (coversAll (checkedPair d (nativeRun h))). now left. }
 assert (W:G Duplex duplexDec k (paired d) (joint (nativeRun h))<->P).
 { split;[intros H;exact (H P A)|].
   intros V P' J. assert (P'=P).
   { refine (exact_label _ _ _ _ _ J A). change (separates ids=true). vm_compute;reflexivity. }
   now subst. }
 unfold classified. cbv zeta. unfold decide.
 destruct b.
 2:{ split;[reflexivity|]. apply W,(proj2 (gating E));discriminate. }
 assert (Link:G Duplex duplexDec k (paired d) (joint (nativeRun h))<->holds q=true).
 { split.
   - intro X. exact (proj1 (gating E) (proj1 W X) eq_refl).
   - intro V. apply W. apply (proj2 (same_claim _ _ _ (substitution E))).
     exact (true_read _ _ _ (substitution E) V). }
 destruct (complete (fst q)) as [L1|L1].
 2:{ split;[reflexivity|]. split;[exact Link|now left]. }
 destruct (complete (snd q)) as [R1|R1].
 2:{ split;[reflexivity|]. split;[exact Link|now right]. }
 case_eq (holds q);intro V.
 - split;[reflexivity|]. split;[reflexivity|].
   split;[now apply Link|now split].
 - split;[reflexivity|]. split.
   + intro X. pose proof (proj1 Link X) as Impossible. rewrite V in Impossible. discriminate.
   + exact (distinguish _ V L1 R1).
Qed.
Definition located h d k:=
 forall q b,member (k,(q,b)) (exposed h d)->
   decide q b=CaptureFault \/ (decide q b=Different /\ realDifference q).
Lemma precise h d k:exact h d->
 ~G Duplex duplexDec k (paired d) (joint (nativeRun h))->located h d k.
Proof.
 intros Report F q b M. specialize (Report _ _ _ M).
 unfold classified in Report. cbv zeta in Report.
 destruct (decide q b);intuition discriminate.
Qed.
Definition evaluated h d:=
 forall k,member k observedIds->
  exists q b,member (k,(q,b)) (exposed h d) /\ classified h d k q b.
Theorem checked h d:evaluated h d.
Proof.
 intros k M.
 assert (L:forall xs:list Entry,member k (map (@fst nat (Readings*bool)) xs)->
              exists q b,member (k,(q,b)) xs).
 { induction xs as [|[j [q b]] t IH];[intros []|]. cbn [map fst member].
   intros [->|H];[exists q,b;now left|].
   destruct (IH H) as [v [flag E]]. exists v,flag. now right. }
 destruct (L (exposed h d) M) as [v [flag E]].
 exists v,flag. split;[exact E|exact (evaluate_all _ _ _ _ _ E)].
Qed.
End Live.
Definition usedFrom h d :=
 let r:=joinedRun (nativeRun h) in
 exists start_ inPtr end_ outPtr call_ i l u,
 readInput image callPlan r=Some (start_,inPtr) /\
 exitCoordinate image callPlan Duplex duplexDec (paired d) r=Some (end_,outPtr) /\
 advance image (prefix callPlan) (start r)=Some call_ /\
 comparator image callPlan=Some i /\ operandData (now call_) i=Some (l,u) /\
 Origin.actualPointers r call_ start_ inPtr l /\ receivedAt h inPtr d /\
 authentic h start_ inPtr d /\ authentic h end_ outPtr d /\
 authentic h (Datatypes.length (past call_)) l d /\
 authentic h (Datatypes.length (past call_)) u d.
Definition checkedSources h d:=
 (exists k,member k pairIds /\ ~G Duplex duplexDec k (paired d) (joint (nativeRun h))) \/
 usedFrom h d.
Theorem physical_reads h d:checkedSources h d.
Proof.
 pose (e:=joint (nativeRun h)).
 destruct (pair_audit_scope d (nativeRun h)) as [[k V]|verified_].
 { left;exists k;exact V. }
 pose proof (proj1 (dependency_iff _ (reducedPair d (nativeRun h))) verified_) as Basis.
 assert (all:forall k,member k ids->G Duplex duplexDec k (paired d) e).
 { intros j _ P M. exact ((proj1 (original_coverage _ _ _ _) Basis) j P M). }
 right. destruct (projection_closes _ _ _ _ _ _ (fixed _ _) (paired d) e all) as [_ [T [ending Sync]]].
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
 pose proof (Origin.pointers _ _ _ _ _ _ _ A S B C) as Captured.
 split;[exact Captured|]. split.
 { pose proof (proj1 (closes _ duplexDec _ (fun x=>x) (paired d) e all)) as Input.
   exact (entry_contact h d c a p ending Input Sync A S). }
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
   comparator image callPlan=Some i /\ operandData (now c) i=Some (l,h) /\
   Correspondence.sample (logData r) (Datatypes.length (past c)) l=Some x /\
   Correspondence.sample (logData r) (Datatypes.length (past c)) h=Some x.
Definition beforeProjection (e:Execution Object) :=
 match initialObject abi e with
 | None=>forall x,exists k,member k residualIds /\ ~G Object fullDec k x e
 | Some x=>(exists k,member k ingressIds /\ ~G Object fullDec k x e) \/ originalReads e x
 end.
Lemma unprojected e: beforeProjection e.
Proof.
 pose proof (entryScope Object fullDec e) as Source.
 unfold ingressCases,physicalEntry in Source. unfold beforeProjection.
 destruct (initialObject abi e) as [x|] eqn:I;[|exact Source].
 destruct Source as [[k V]|all].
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
   (exists k,member k pairIds /\ ~G Duplex duplexDec k (paired d) (joint e))) \/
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
(* Project the two sides from the very same physical execution. *)
Lemma jointOutput e:
 finalObject abi (joint e)=option_map stored (finalObject abi e).
Proof.
 unfold finalObject,exitObject,readObject,joint.
 cbn [decoder joinedActivation actions operandsAtCall resultAddress normalExit incoming].
 destruct (normalExit (decoder e));[|reflexivity].
 rewrite world_after. destruct (argument _ _);[|reflexivity].
 exact (stored_lookup _ _).
Qed.
Lemma recoverStored x d:option_map stored x=Some (paired d)->option_map displayKey x=Some d.
Proof.
 destruct x as [a|];[|discriminate]. cbn [option_map stored paired].
 injection 1 as <- _. reflexivity.
Qed.
Lemma by_joint d e:
 satisfies (independentLeaves (reducedPair (bound d e) e))->agreed e (bound d e).
Proof.
 intro A. pose proof (proj1 (dependency_iff _ (reducedPair _ _)) A) as Y.
 pose proof (proj1 (original_coverage _ _ _ _) Y) as Z.
 assert (H:forall k,member k ids->G Duplex duplexDec k (paired (bound d e)) (joint e))
   by (intros k _ Q M;exact (Z _ Q M)).
 destruct (closes _ _ _ (fun x=>x) _ _ H) as [I [R _]].
 unfold physicalEntry in I. unfold physicalExit in R.
 rewrite jointInput in I. rewrite jointOutput in R.
 destruct (projected e) as [X W]. apply documents.
 - rewrite X. now apply recoverStored.
 - rewrite W. now apply recoverStored.
Qed.
Fixpoint common (a b:list nat):list nat:=match a with
 | []=>[]
 | k::xs=>if memberDec k b then k::common xs b else common xs b end.
Lemma both x a b:member x a->member x b->member x (common a b).
Proof.
 induction a as [|k t IH];[intros []|]. cbn [member common].
 intros [E|M] L;destruct (memberDec k b) as [H|H].
 - now left.
 - subst;contradiction.
 - right;auto.
 - auto.
Qed.
Lemma entry_failure D dec (e:Execution D) k:
 match physicalEntry D e with
 | Some x=>~G D dec k x e->member k ingressIds
 | None=>True end.
Proof.
 destruct (physicalEntry D e) as [x|] eqn:I;[|trivial].
 intro F. destruct (memberDec k ingressIds) as [M|M];[exact M|].
 exfalso. apply F. pose (a:=project abi e). intros Q L.
 apply (coversAll (summary D dec x a)) in L as [P|V].
 - change (member (k,Q) (substitute D dec a x (physicalEntry D e))) in P.
   rewrite I in P. apply (coversAll (specialized D dec a x)) in P as [P|P].
   + exfalso. apply M. exact (named _ _ _ P).
   + exact (verified (specialized D dec a x) k Q P).
 - exact (verified (summary D dec x a) k Q V).
Qed.
Definition projectedIds:=Eval lazy in common pairIds ingressIds.
Definition inputObserved e:=
 match initialObject abi e with Some x=>present (snd (displayKey x))|None=>false end.
Definition activeIds e:=if inputObserved e then projectedIds else pairIds.
Lemma from_current e:
 inputObserved e=true->
 physicalEntry Duplex (joint e)=Some (paired (bound (baseline e) e)).
Proof.
 unfold physicalEntry. rewrite jointInput.
 unfold inputObserved,bound,baseline,reference.
 destruct (initialObject abi e) as [x|];[|discriminate].
 cbn [option_map]. unfold stored,displayKey,wanted. cbv zeta. rewrite installedFrames.
 destruct (OwnerPath.equal _ _);[|discriminate].
 destruct (Rows.valid _);[|discriminate].
 unfold RowGeometry.inspect. destruct (RowGeometry.measured _);[|discriminate].
 destruct (RowGeometry.equal _ _);[reflexivity|discriminate].
Qed.
Definition physicalFault e:=
 exists k,member k (activeIds e) /\
 ~G Duplex duplexDec k (paired (bound (baseline e) e)) (joint e).
Theorem physical_scope e:physicalFault e \/ agreed e (bound (baseline e) e).
Proof.
 destruct (pair_audit_scope (bound (baseline e) e) e) as [[k [M F]]|V].
 - left. exists k. split;[|exact F]. unfold activeIds.
   destruct (inputObserved e) eqn:B;[|exact M]. refine (both k pairIds ingressIds M _).
   pose proof (entry_failure Duplex duplexDec (joint e) k) as W.
   rewrite (from_current _ B) in W. exact (W F).
 - right. exact (by_joint _ _ V).
Qed.
Definition identified h :=
 let e:=nativeRun h in let d:=bound (baseline e) e in
 exists k,member k (activeIds e) /\
 ~G Duplex duplexDec k (paired d) (joint e) /\ Live.located h d k.
Theorem attribution h:physicalFault (nativeRun h)->identified h.
Proof.
 intros [k [A F]]. exists k. split;[exact A|].
 split;[exact F|exact (Live.precise _ _ _ (Live.evaluate_all _ _) F)].
Qed.
Module Dated.
Definition Point:=(nat*Z)%type.
Definition receipt h:option Point:=
 option_map (fun ptr=>(Datatypes.length (setup (nativeRun h)),ptr)) (liveWord h).
Definition preCopy h:option Point:=
 match tick,liveWord h with Some n,Some ptr=>Some(n,ptr)|_,_=>None end.
Definition argumentPoint (which:Z*Z->Z) h:option Point:=
 let r:=joinedRun (nativeRun h) in
 match advance image (prefix callPlan) (start r) with
 | None=>None
 | Some c=>
    let n:=Datatypes.length (past c) in
    match Capture.nth (map ABITrace.outerMark (records h)) (S n) with
    | Some (_,_::l::r::[])=>Some(n,which (l,r))
    | _=>None end
 end.
Definition chosen h p d:=
 exists n ptr,p=Some (n,ptr) /\
   Time.key displayKey (originWorld h) (records h) n ptr=Some d.
Definition reference h:=bound (baseline (nativeRun h)) (nativeRun h).
Lemma entryPosition h:
 inputObserved (nativeRun h)=true->chosen h (receipt h) (reference h).
Proof.
 intro B.
 pose proof (recovered abi (encodeSite measuredSites) (decodeSite measuredSites) h) as R.
 fold (nativeRun h) in R. destruct R as [T [I _]].
 pose proof (from_current (nativeRun h) B) as S. unfold physicalEntry in S.
 rewrite jointInput in S. unfold initialObject,entryObject,readObject in S.
 unfold receipt,liveWord. destruct (argument _ _) as [ptr|] eqn:K;[|discriminate].
 exists (Datatypes.length (setup (nativeRun h))),ptr. split;[reflexivity|].
 unfold Time.key. rewrite <-T,Time.boundary,<-I.
 exact (recoverStored _ _ S).
Qed.
Lemma instant h n ptr d:sampledAt h n ptr=Some (paired d)->
 Time.key displayKey (originWorld h) (records h) n ptr=Some d.
Proof.
 unfold sampledAt,Time.key. generalize (originWorld h) (records h). intros w xs.
 revert w n. induction xs as [|a t IH];intros w [|n];cbn [readAt];try discriminate.
 2:{ exact (IH (successor a) n). }
 cbn [Time.worldAt]. destruct (atPointer ptr _);[|discriminate].
 unfold paired. now injection 1.
Qed.
Lemma beforePosition h d:nativeRead h=Some (paired d)->chosen h (preCopy h) d.
Proof.
 unfold preCopy,nativeRead. destruct tick as [n|],(liveWord h) as [ptr|];try discriminate.
 intro T. exists n,ptr. split;[reflexivity|apply instant;exact T].
Qed.
Lemma comparePositions h a b:comparisonRead h=Some (a,b)->
 (forall d,a=paired d->chosen h (argumentPoint fst h) d) /\
 (forall d,b=paired d->chosen h (argumentPoint snd h) d).
Proof.
 unfold comparisonRead,argumentPoint. destruct (advance _ _ _) as [c|];[|discriminate].
 unfold fromRecords. cbv zeta. destruct (Capture.nth _ (Datatypes.length _)) as [[site obs]|];[|discriminate].
 destruct (Capture.nth _ _) as [[enter [|x [|y [|z [|other more]]]]]|];try discriminate.
 destruct (andb _ _);[|discriminate].
 destruct (sampledAt _ _ y) as [l|] eqn:L;[|discriminate].
 destruct (sampledAt _ _ z) as [r|] eqn:R;[|discriminate].
 injection 1 as <- <-. split;intros d E;subst.
 all:eexists;eexists;split;[reflexivity|apply instant;assumption].
Qed.
Definition pinned h v p:=forall d,v=Some (paired d)->chosen h p d.
Lemma input_pin h:inputObserved (nativeRun h)=true->
 pinned h (Some (paired (reference h))) (receipt h).
Proof. intros E d K. unfold paired in K. injection K as <- _. now apply entryPosition. Qed.
Lemma lhs_pin h:pinned h (option_map fst (comparisonRead h)) (argumentPoint fst h).
Proof.
 intros d T. destruct (comparisonRead h) as [[a b]|] eqn:H;[|discriminate].
 exact (proj1 (comparePositions _ _ _ H) d (ltac:(now injection T))).
Qed.
Lemma rhs_pin h:pinned h (option_map snd (comparisonRead h)) (argumentPoint snd h).
Proof.
 intros d T. destruct (comparisonRead h) as [[a b]|] eqn:H;[|discriminate].
 exact (proj2 (comparePositions _ _ _ H) d (ltac:(now injection T))).
Qed.
Definition Pins:=(option Point*option Point)%type.
Record Traced h (rows:list Live.Entry):=traced {
 dated:list (Live.Entry*Pins);
 unchanged:map (@fst Live.Entry Pins) dated=rows;
 stamp:inputObserved (nativeRun h)=true->
   forall k q b l r,member ((k,(q,b)),(l,r)) dated->
   pinned h (fst q) l /\ pinned h (snd q) r
}.
Arguments traced {h rows}.
Arguments dated {h rows}.
Arguments unchanged {h rows}.
Arguments stamp {h rows}.
Definition stop h:Traced h [].
Proof. refine (traced [] eq_refl _);intros _ k q b l r []. Defined.
Definition step h k x y b l r {xs} (t:Traced h xs)
 (L:inputObserved (nativeRun h)=true->pinned h x l)
 (R:inputObserved (nativeRun h)=true->pinned h y r):
 Traced h ((k,((x,y),b))::xs).
Proof.
 refine (traced (((k,((x,y),b)),(l,r))::dated t) _ _).
 - cbn [map fst]. now rewrite (unchanged t).
 - intros E i q active a c [U|T].
   + injection U as -> -> -> -> ->. exact (conj (L E) (R E)).
   + exact (stamp t E i q active a c T).
Defined.
Ltac locate_read v h :=
 lazymatch v with
 | Some (paired (reference h))=>constr:(receipt h)
 | nativeRead h=>constr:(preCopy h)
 | option_map (@fst _ _) (comparisonRead h)=>constr:(argumentPoint fst h)
 | option_map (@snd _ _) (comparisonRead h)=>constr:(argumentPoint snd h)
 end.
Ltac bind_read :=
 intro;first [apply input_pin;assumption|exact (beforePosition _)|apply lhs_pin|apply rhs_pin].
Ltac dates :=
 lazymatch goal with
 | |-Traced ?h []=>exact (stop h)
 | |-Traced ?h ((?k,((?x,?y),?b))::?xs)=>
   let L:=locate_read x h in let R:=locate_read y h in
   refine (step h k x y b L R _ _ _);[dates|bind_read|bind_read]
 end.
Definition inventory h:Traced h (Live.exposed h (reference h)).
Proof. unfold Live.exposed;dates. Defined.
(* For a real difference, the two objects either differed at the
   earlier clock, or a specific instruction first changed an object.
   Compared addresses may alias. No monotone contents assumption. *)
Definition tracedDifference h q l r :=
 exists a b left_ right_ X Y,
 l=Some (a,left_) /\ r=Some (b,right_) /\
 fst q=Some (paired X) /\ snd q=Some (paired Y) /\ X<>Y /\
 Time.key displayKey (originWorld h) (records h) a left_=Some X /\
 Time.key displayKey (originWorld h) (records h) b right_=Some Y /\
 Time.interval displayKey (originWorld h) (records h) a b left_ right_ X Y.
Definition result h:=
 map (@fst Live.Entry Pins) (dated (inventory h))=Live.exposed h (reference h) /\
 forall k q b l r,member ((k,(q,b)),(l,r)) (dated (inventory h))->
 inputObserved (nativeRun h)=true->
 Live.decide q b=Live.Different->tracedDifference h q l r.
Theorem localize h:result h.
Proof.
 split;[apply unchanged|].
 intros k q b l r L Ready D.
 assert (M:member (k,(q,b)) (Live.exposed h (reference h))).
 { rewrite <-(unchanged (inventory h)).
   exact (ActivationFlow.image_map (@fst Live.Entry Pins) _ _ L). }
 pose proof (Live.evaluate_all _ _ _ _ _ M) as H. unfold Live.classified in H. cbv zeta in H.
 rewrite D in H. destruct H as [_ [_ [u [v [A [B [N _]]]]]]].
 destruct (stamp _ Ready _ _ _ _ _ L) as [X Y].
 destruct (X u A) as [a [left_ [At Q]]].
 destruct (Y v B) as [c [right_ [Bt R]]].
 exists a,c,left_,right_,u,v. split;[exact At|]. split;[exact Bt|].
 split;[exact A|]. split;[exact B|]. split;[exact N|].
 split;[exact Q|]. split;[exact R|].
 exact (Time.explain_at _ displayDec _ _ _ _ _ _ _ _ Q R N).
Qed.
End Dated.

Definition streamClaim h packet :=
 let e:=nativeRun h in
 rawAudit (baseline e) h packet /\
 Live.evaluated h (bound (baseline e) e) /\ Dated.result h /\
 (~comparedObjects h->
  identified h /\
  exists k,member k residualIds /\ ~sheetG k (bound (baseline e) e) (display e)).
Theorem stream_result h packet:streamClaim h packet.
Proof.
 unfold streamClaim. cbv zeta. split;[apply raw_result|]. split;[apply Live.checked|]. split;[apply Dated.localize|].
 intro N. pose proof (recovered abi (encodeSite measuredSites) (decodeSite measuredSites) h) as K.
 assert (F:~agreed (nativeRun h) (bound (baseline (nativeRun h)) (nativeRun h))).
 { intro H. exact (N (preserves_stream h (nativeRun h) K H)). }
 split.
 - destruct (physical_scope (nativeRun h)) as [L|L];[now apply attribution|contradiction].
 - destruct (locate_native _ _ F) as [k T]. now exists k.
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

(* These lists have different quantifiers. The last list names queries,
   not solved leaves. Only the global reduction can delete a member of G. *)
Inductive Scopes:Type:=scopes (universal residual ingress source:list nat)
 (dependencies:list (nat*nat)) (joined measured canonical typed:list nat).
Eval lazy in (scopes provenIds residualIds ingressDone ingressIds pairEdges pairIds signalsAt projectedIds Live.observedIds).
