(* The C++ call boundary is open. Quantify over all intermediate states,
   regardless of how an implementation, callback or another thread reached
   them. Qt object state is from the trusted public object semantics. The
   monitor may be absent or arbitrary; it is not a source of that state. *)
Require Export NativeTrace.

Record NativeState (D:Type) := world {
 objects:QtStore D; storage:Heap
}.
Arguments objects {D}.
Arguments storage {D}.
(* The optional observations of the external ABI are checked by respond.
   They do not determine the C++ successor, or the state at native exit. *)
Record InstructionEvent (D:Type) := instructionEvent {
 ordinal:nat; controlBits:option (nat*Z); abiWords:list Z; successor:NativeState D;
 response:option (bool*Value); copyView:list (Z*D)
}.
Arguments ordinal {D}.
Arguments controlBits {D}.
Arguments abiWords {D}.
Arguments successor {D}.
Arguments response {D}.
Arguments copyView {D}.
Record Activation (D:Type):=activation {
 operandsAtCall:list Z; incoming:NativeState D;
 actions:list (InstructionEvent D); normalExit:option nat; resultAddress:option Z
}.
Arguments operandsAtCall {D}.
Arguments incoming {D}.
Arguments actions {D}.
Arguments normalExit {D}.
Arguments resultAddress {D}.
Fixpoint terminal {D} (q:NativeState D) (xs:list (InstructionEvent D)):NativeState D:=
 match xs with []=>q | x::t=>terminal (successor x) t end.
Definition entryObject {D} port (a:Activation D):=
 readObject (operandsAtCall a) (documentArgument port) (objects (incoming a)).
Definition exitObject {D} port (a:Activation D):=
 match normalExit a with
 | None=>None
 | Some _=>readObject (slotsAfter port (operandsAtCall a) (resultAddress a)) (documentArgument port)
                   (objects (terminal (incoming a) (actions a)))
 end.

(* Changes are calculated by the projection, never supplied as a
   successful simulation. Explicit absence represents lifetime loss. *)
Definition projectStep {D} ptr (x:InstructionEvent D):Step D:=
 let q:=successor x in
 let patch:=match ptr with
 | Some a=>(a,lookupQt a (objects q))::[] | None=>[] end in
 let value:=match response x with
 | None=>None | Some (exceptional,v)=>Some (reply exceptional v (storage q)) end in
 sourceStep D (ordinal x) (controlBits x) (abiWords x) patch value (copyView x) (storage q).
Definition projectCall {D} port (a:Activation D) :=
 let ptr:=argument (slotsAfter port (operandsAtCall a) (resultAddress a)) (documentArgument port) in
 invocation D (operandsAtCall a) (objects (incoming a))
     (map (projectStep ptr) (actions a)) (normalExit a) (resultAddress a).

Lemma literal_self z: Z.eqb z z=true.
Proof.
 destruct z as [|p|p];[reflexivity| |];induction p;cbn;auto.
Qed.
Lemma store_projection {D} ptr (xs:list (InstructionEvent D)):forall q shadow,
 lookupQt ptr shadow=lookupQt ptr (objects q)->
 lookupQt ptr (runStore shadow (map (projectStep (Some ptr)) xs))=
 lookupQt ptr (objects (terminal q xs)).
Proof.
 induction xs as [|x xs IH];intros q shadow Eq;[exact Eq|].
 cbn [map terminal runStore]. apply IH.
 cbn [projectStep changes app lookupQt]. now rewrite literal_self.
Qed.
Theorem return_projection {D} port (a:Activation D):
 atReturn port (projectCall port a)=exitObject port a.
Proof.
 unfold atReturn,projectCall,exitObject,readObject.
 cbn [returnSite body before argumentsAtEntry returnedAddress].
 destruct (normalExit a);[|reflexivity].
 destruct (argument (slotsAfter port (operandsAtCall a) (resultAddress a)) (documentArgument port)) as [ptr|];[|reflexivity].
 now apply store_projection.
Qed.

(* Raw application events and the measured channel have different types.
   No additional execution record is required even for a missing channel. *)
Record Execution (D:Type):=execution {
 receiver:Z; globalsAtEntry:Addresses; initialWorld:NativeState D;
 encoder:Activation D; decoder:Activation D;
 setup:list (InstructionEvent D); transport:list (InstructionEvent D);
 teardown:list (InstructionEvent D); monitor:option (Observations D)
}.
Arguments receiver {D}.
Arguments globalsAtEntry {D}.
Arguments initialWorld {D}.
Arguments encoder {D}.
Arguments decoder {D}.
Arguments setup {D}.
Arguments transport {D}.
Arguments teardown {D}.
Arguments monitor {D}.
Definition evidence {D} (e:Execution D) :=
 match monitor e with
 | Some r=>r
 | None=>observations D None None None None true end.
Definition project {D} layout (e:Execution D):=
 pairOf D (receiver e) (storage (initialWorld e)) (globalsAtEntry e)
  (projectCall (writer layout) (encoder e)) (projectCall (reader layout) (decoder e))
  (map (projectStep None) (setup e)) (map (projectStep None) (transport e))
  (map (projectStep None) (teardown e)) (evidence e).
Definition initialObject {D} layout (e:Execution D):=entryObject (writer layout) (encoder e).
Definition finalObject {D} layout (e:Execution D):=exitObject (reader layout) (decoder e).
Theorem boundaries {D} layout (e:Execution D):
 nativeInput layout (project layout e)=initialObject layout e /\
 nativeOutput layout (project layout e)=finalObject layout e.
Proof.
 split;[reflexivity|]. exact (return_projection _ _).
Qed.

Section Complete.
Variable p:Program.
Variable plan:Schedule.
Variable layout:Ports.
Variable D:Type.
Variable dec:forall a b:D,{a=b}+{a<>b}.
Variable ids:list nat.
Variable fixed:fixedSource p plan layout D dec ids.
Definition caseAt k d (e:Execution D):=sourceVC p plan layout D dec k d (project layout e).
Definition locate d (e:Execution D)
 (bad:finalObject layout e<>Some d):
 {k:nat|member k ids /\ ~caseAt k d e}.
Proof.
 apply (sourceFailure p plan layout D dec ids fixed d (project layout e)).
 rewrite (proj2 (boundaries layout e));exact bad.
Defined.
Theorem projection_closes d e:
 (forall k,member k ids->caseAt k d e)->
 finalObject layout e=Some d /\
 satisfies (frontier (chainProof p plan D dec d (receiptOf (project layout e))
                   (nativeBinding plan (project layout e)))) /\
 exists b,synchronized p (initial (entryData (receiptOf (project layout e))))
                         (chronology (project layout e)) b.
Proof.
 intro H. rewrite <-(proj2 (boundaries layout e)).
 exact (sourceCloses _ _ _ _ _ _ fixed d _ H).
Qed.
End Complete.

Definition coverBoth p plan layout D dec ids
 (fixed:fixedSource p plan layout D dec ids) d (e:Execution D)
 (bad:~(initialObject layout e=Some d /\ finalObject layout e=Some d)):
 {k:nat|member k ids /\ ~caseAt p plan layout D dec k d e}.
Proof.
 destruct (option_dec dec (initialObject layout e) (Some d)) as [E|E].
 - apply (locate _ _ _ _ _ _ fixed d e). intro F;exact (bad (conj E F)).
 - apply (missingInput p plan layout D dec ids fixed d (project layout e)).
   rewrite (proj1 (boundaries layout e));exact E.
Defined.
Print Assumptions coverBoth.
(* Before segmentation there are no designated activations and no
   separately supplied addresses or copies of the world at either end.
   The ABI samples belong to the physical instruction stream. The observer
   may be absent, incomplete or inconsistent with the stream. *)
Record Stream (D:Type):=stream {
 originThis:Z; originSymbols:Addresses; originWorld:NativeState D;
 records:list (InstructionEvent D); measurements:option (Observations D)
}.
Arguments originThis {D}.
Arguments originSymbols {D}.
Arguments originWorld {D}.
Arguments records {D}.
Arguments measurements {D}.
Section Linear.
Context {D:Type}.
Local Abbreviation Tick:=(InstructionEvent D).
Local Abbreviation World:=(NativeState D).
Record Part:=part {taken:list Tick; stopped:option Tick; remaining:list Tick}.
Fixpoint through (hit:nat->bool) (xs:list Tick):Part:=
 match xs with
 | []=>part [] None []
 | a::t=>if hit (ordinal a) then part (a::[]) (Some a) t else
     let r:=through hit t in part (a::taken r) (stopped r) (remaining r)
 end.
Definition lastOf (q:World) r:=
 match stopped r with Some a=>successor a|None=>terminal q (taken r) end.
Lemma through_exact hit xs:
 let r:=through hit xs in
 taken r++remaining r=xs /\
 forall q,terminal q (taken r)=lastOf q r.
Proof.
 induction xs as [|a t IH];[split;reflexivity|].
 cbn [through]. destruct (hit (ordinal a));[split;reflexivity|].
 destruct IH as [F L]. split;[cbn [taken remaining app];now rewrite F|].
 intro q. cbn [taken terminal]. exact (L (successor a)).
Qed.
(* A reentrant invocation of a driver site cannot be mistaken for
   its caller. Count neither actions nor auxiliary calls. Only the site
   whose result is to be consumed must be unambiguous in this stream. *)
Fixpoint unvisited site xs :=
 match xs with
 | []=>true
 | a::t=>if nat_dec (ordinal (a:Tick)) site then false else unvisited site t end.
Definition uniqueSite site xs :=
 let part_:=through (fun pc=>same nat_dec pc site) xs in
 match stopped part_ with Some _=>unvisited site (remaining part_)|None=>false end.
Definition onEntry port (a:Tick):=same nat_dec (ordinal a) (bodyStart port).
Definition stopAt port pc:=orb (same nat_dec pc (bodyStart port)) (knownReturn pc (returns port)).
Definition ended port r :=
 match stopped r with
 | Some x=>if same nat_dec (ordinal x) (bodyStart port) then None else
           if knownReturn (ordinal x) (returns port) then Some x else None
 | None=>None end.
Definition directResult (x:Tick):=
 match abiWords x with a::[]=>Some a|_=>None end.
Record Span:=spanOf {
 beforeCall:list Tick; activeCall:Activation D; afterCall:list Tick;
 followingWorld:World; suppliedObject:option D; producedObject:option D
}.
Definition notCalled (q:World) lead rest :=
 spanOf lead (activation D [] q [] None None) rest q None None.
Definition segmentAt site port q xs :=
 let prefix:=through (fun pc=>same nat_dec pc site) xs in
 let lead:=taken prefix in let start:=lastOf q prefix in
 match remaining prefix with
 | []=>notCalled start lead []
 | a::t=>if onEntry port a then
   let section:=through (stopAt port) t in
   let last:=ended port section in
   let result:=if returnsDocument port then
       match last with Some x=>directResult x|None=>None end else None in
   let endWorld:=lastOf (successor a) section in
   spanOf lead (activation D (abiWords a) start (a::taken section)
                                (option_map ordinal last) result)
     (remaining section) endWorld
     (readObject (abiWords a) (documentArgument port) (objects start))
     (match last with
      | Some x=>readObject (slotsAfter port (abiWords a) result) (documentArgument port)
                           (objects (successor x))
      | None=>None end)
   else notCalled start lead (a::t)
 end.

Definition completeSpan port q xs s :=
 let c:=activeCall s in
 beforeCall s++actions c++afterCall s=xs /\
 incoming c=terminal q (beforeCall s) /\
 followingWorld s=terminal (incoming c) (actions c) /\
 entryObject port c=suppliedObject s /\ exitObject port c=producedObject s.
Lemma absent port (q:World):entryObject port (activation D [] q [] None None)=None.
Proof.
 unfold entryObject,readObject. cbn [operandsAtCall incoming].
 now destruct (documentArgument port).
Qed.
Lemma ended_last port r x:ended port r=Some x->forall q,lastOf q r=successor x.
Proof.
 unfold ended,lastOf. destruct (stopped r) as [y|];[|discriminate].
 destruct (same _ _ _);[discriminate|].
 destruct (knownReturn _ _);congruence.
Qed.
Theorem segment_exact site port q xs:completeSpan port q xs (segmentAt site port q xs).
Proof.
 pose proof (through_exact (fun pc=>same nat_dec pc site) xs) as [F L].
 unfold segmentAt,completeSpan.
 destruct (through _ xs) as [lead end_ [|a t]]; cbn [taken remaining] in F,L|-*.
 - cbn [notCalled beforeCall activeCall afterCall actions incoming followingWorld].
   split;[exact F|]. split;[symmetry;apply L|].
   split;[reflexivity|]. split;[apply absent|reflexivity].
 - destruct (onEntry port a).
 2:{ cbn [notCalled beforeCall activeCall afterCall actions incoming followingWorld app].
     split;[exact F|]. split;[symmetry;apply L|].
     split;[reflexivity|]. split;[apply absent|reflexivity]. }
 pose proof (through_exact (stopAt port) t) as [B Z].
 cbn [beforeCall activeCall afterCall actions incoming followingWorld app].
 split;[now rewrite B|]. split;[symmetry;apply L|].
 split;[cbn [terminal];symmetry;apply Z|]. split;[reflexivity|].
 unfold exitObject. cbn [normalExit incoming actions terminal resultAddress operandsAtCall].
 rewrite Z. destruct (ended _ _) as [x|] eqn:R;[|reflexivity].
 rewrite (ended_last _ _ _ R). reflexivity.
Qed.

Definition gatherAt site port q xs :=
 if uniqueSite site xs then segmentAt site port q xs else notCalled q [] xs.
Theorem gather_exact site port q xs:completeSpan port q xs (gatherAt site port q xs).
Proof.
 unfold gatherAt. destruct (uniqueSite _ _);[apply segment_exact|].
 unfold completeSpan. cbn [beforeCall activeCall actions notCalled incoming followingWorld
    producedObject afterCall suppliedObject app terminal].
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 split;[apply absent|reflexivity].
Qed.
Definition followReader show layout w :=
 match normalExit (activeCall w) with
 | Some _=>gatherAt show (reader layout) (followingWorld w) (afterCall w)
 | None=>notCalled (followingWorld w) [] (afterCall w) end.
Lemma continuation_exact show layout w:
 completeSpan (reader layout) (followingWorld w) (afterCall w) (followReader show layout w).
Proof.
 unfold followReader. destruct (normalExit _);[apply gather_exact|].
 unfold completeSpan. cbn [beforeCall activeCall actions notCalled incoming followingWorld
    producedObject afterCall suppliedObject app terminal].
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 split;[apply absent|reflexivity].
Qed.
Definition recover layout pub show (r:Stream D):Execution D:=
 let w:=gatherAt pub (writer layout) (originWorld r) (records r) in
 let d:=followReader show layout w in
 execution D (originThis r) (originSymbols r) (originWorld r)
  (activeCall w) (activeCall d) (beforeCall w) (beforeCall d) (afterCall d) (measurements r).
Definition linkedStream layout pub show (r:Stream D) (e:Execution D):=
 let w:=gatherAt pub (writer layout) (originWorld r) (records r) in
 let d:=followReader show layout w in
 setup e++actions (encoder e)++transport e++actions (decoder e)++teardown e=records r /\
 incoming (encoder e)=terminal (originWorld r) (setup e) /\
 incoming (decoder e)=terminal (terminal (incoming (encoder e)) (actions (encoder e))) (transport e) /\
 initialObject layout e=suppliedObject w /\ finalObject layout e=producedObject d.
Theorem recovered layout pub show r:linkedStream layout pub show r (recover layout pub show r).
Proof.
 unfold linkedStream,recover,initialObject,finalObject.
 pose proof (gather_exact pub (writer layout) (originWorld r) (records r)) as W.
 pose proof (continuation_exact show layout (gatherAt pub (writer layout) (originWorld r) (records r))) as R.
 unfold completeSpan in W,R. cbn [setup encoder decoder actions transport teardown].
 destruct W as [F [S [T [I _]]]]. destruct R as [B [U [_ [_ E]]]].
 split;[now rewrite B|]. split;[exact S|]. split;[now rewrite <-T|]. exact (conj I E).
Qed.
End Linear.
