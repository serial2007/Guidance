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
 actions:list (InstructionEvent D); normalExit:option nat
}.
Arguments operandsAtCall {D}.
Arguments incoming {D}.
Arguments actions {D}.
Arguments normalExit {D}.
Fixpoint terminal {D} (q:NativeState D) (xs:list (InstructionEvent D)):NativeState D:=
 match xs with []=>q | x::t=>terminal (successor x) t end.
Definition entryObject {D} port (a:Activation D):=
 readObject (operandsAtCall a) (documentArgument port) (objects (incoming a)).
Definition exitObject {D} port (a:Activation D):=
 match normalExit a with
 | None=>None
 | Some _=>readObject (operandsAtCall a) (documentArgument port)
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
 sourceStep D (ordinal x) (controlBits x) (abiWords x) patch value (copyView x).
Definition projectCall {D} port (a:Activation D) :=
 let ptr:=argument (operandsAtCall a) (documentArgument port) in
 invocation D (operandsAtCall a) (objects (incoming a))
     (map (projectStep ptr) (actions a)) (normalExit a).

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
 cbn [returnSite body before argumentsAtEntry].
 destruct (normalExit a);[|reflexivity].
 destruct (argument (operandsAtCall a) (documentArgument port)) as [ptr|];[|reflexivity].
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
