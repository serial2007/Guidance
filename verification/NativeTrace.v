(* Open execution semantics at the C++/Qt ABI. Physical object histories
   and the observer's copies are separate data. No input is required to
   be a run, returned normally, or to be reproducible by the VM. *)
Require Export Correspondence.

Record Port:=port {
 bodyStart:nat; returns:list nat; documentArgument:nat; wireArgument:nat; returnsDocument:bool
}.
Record Ports:=ports { writer:Port; reader:Port }.

(* External Qt values are opaque. Contents of the store can change on
   any source step (including recursion, callbacks and interference).
   A deletion shadows earlier bindings. There is no distinguished final
   document, comparison bit, transition function or assumed replay. *)
Definition QtStore (D:Type):=list (Z*option D).
Fixpoint lookupQt {D:Type} (ptr:Z) (heap:QtStore D) :=
 match heap with
 | []=>None
 | (at_,datum)::suffixSteps=>if Z.eqb ptr at_ then datum else lookupQt ptr suffixSteps end.
Fixpoint argument (args:list Z) (n:nat) :=
 match args,n with
 | [],_=>None
 | x::_,O=>Some x
 | _::suffixSteps,S k=>argument suffixSteps k end.
Definition readObject {D} (args:list Z) index (objects:QtStore D):option D:=
 match argument args index with Some z=>lookupQt z objects|None=>None end.

(* The native instruction stream is independent of the values consumed
   by replay. The VM computes the next PC, then compares the observations.
   Instructions outside the captured image cannot silently advance. *)
Record Step (D:Type):=sourceStep {
 location:nat; control:option (nat*Z); bindings:list Z; changes:QtStore D;
 qtResponse:option Reply; modelView:list (Z*D); nativeHeap:Heap
}.
Arguments location {D}.
Arguments control {D}.
Arguments bindings {D}.
Arguments changes {D}.
Arguments qtResponse {D}.
Arguments modelView {D}.
Arguments nativeHeap {D}.
Definition emit {D} (s:Step D):Event D:=event D (qtResponse s) (modelView s).
Fixpoint runStore {D} (s:QtStore D) (xs:list (Step D)):QtStore D :=
 match xs with
 | []=>s
 | x::suffixSteps=>runStore (changes x++s) suffixSteps end.

(* An ABI invocation can stop without returning. Its semantic result
   is projected from its actual argument slot in the evolving Qt world.
   Occurrence numbers, byte payloads and successful capture are never
   used to compute that result. *)
Record Invocation (D:Type):=invocation {
 argumentsAtEntry:list Z; before:QtStore D; body:list (Step D);
 returnSite:option nat; returnedAddress:option Z
}.
Arguments argumentsAtEntry {D}.
Arguments before {D}.
Arguments body {D}.
Arguments returnSite {D}.
Arguments returnedAddress {D}.
Definition slotsAfter port (args:list Z) (result:option Z) :=
 if returnsDocument port then match result with Some x=>x::[]|None=>[] end else args.
Definition atEntry {D} port (a:Invocation D) :=
 readObject (argumentsAtEntry a) (documentArgument port) (before a).
Definition atReturn {D} port (a:Invocation D):option D :=
 match returnSite a with
 | None=>None
 | Some _=>readObject (slotsAfter port (argumentsAtEntry a) (returnedAddress a)) (documentArgument port)
               (runStore (before a) (body a)) end.

(* The C++ monitor stores an incomplete field on observation failure.
   These objects do not alias the model log or the abstract Qt store. *)
Record Field (D:Type):=field {
 stamp:nat; observedSite:nat; object:Z; complete:bool; bytes:D
}.
Arguments stamp {D}.
Arguments observedSite {D}.
Arguments object {D}.
Arguments complete {D}.
Arguments bytes {D}.
Definition unpack {D} (v:option (Field D)):option D:=
 match v with Some f=>if complete f then Some (bytes f) else None|_=>None end.
Record Observations (D:Type):=observations {
 inputField:option (Field D); outputField:option (Field D);
 wireOut:option (Field (list Z)); wireIn:option (Field (list Z));
 interrupted:bool
}.
Arguments inputField {D}.
Arguments outputField {D}.
Arguments wireIn {D}.
Arguments wireOut {D}.
Arguments interrupted {D}.

Record InvocationPair (D:Type):=pairOf {
 thisPtr:Z; processMemory:Heap; addresses:Addresses;
 encodeCall:Invocation D; decodeCall:Invocation D;
 lead:list (Step D); between:list (Step D); suffixSteps:list (Step D);
 observed:Observations D
}.
Arguments thisPtr {D}.
Arguments processMemory {D}.
Arguments addresses {D}.
Arguments encodeCall {D}.
Arguments decodeCall {D}.
Arguments lead {D}.
Arguments between {D}.
Arguments suffixSteps {D}.
Arguments observed {D}.
Definition chronology {D} (a:InvocationPair D) :=
 lead a++body (encodeCall a)++between a++body (decodeCall a)++suffixSteps a.
Definition receiptOf {D} (a:InvocationPair D) :=
 run D (context (thisPtr a) (processMemory a) (addresses a)) (map emit (chronology a)).
Definition nativeInput {D} layout (a:InvocationPair D) :=atEntry (writer layout) (encodeCall a).
Definition nativeOutput {D} layout (a:InvocationPair D) :=atReturn (reader layout) (decodeCall a).

Definition nat_dec (a b:nat):{a=b}+{a<>b}.
Proof. decide equality. Defined.
Definition z_dec (a b:Z):{a=b}+{a<>b}.
Proof. repeat decide equality. Defined.
Definition wire_dec (a b:list Z):{a=b}+{a<>b}.
Proof. decide equality;apply z_dec. Defined.
Definition same {A:Type} (dec:forall x y:A,{x=y}+{x<>y}) a b:bool :=
 if dec a b then true else false.
Lemma same_yes {A} dec (a b:A):same dec a b=true->a=b.
Proof. unfold same;destruct (dec a b);congruence. Qed.
Definition booleanConversion op a:=
 match opcode op with
 | Op_trunc=>andb (I.eqb (bits a) 8%uint63) (I.eqb (width op) 1%uint63)
 | Op_zext=>andb (I.eqb (bits a) 1%uint63) (I.eqb (width op) 8%uint63)
 | _=>false end.
Definition operandObserved p s:option (nat*Z):=
 match fetch p (pc s) with
 | Some op=>match opcode op,args op with
   | Op_ret,a::[]=>
     if I.eqb (bits a) 1%uint63 then
       (* The observer zero-extends the actual i1, even for a register
          whose previous wider occupant had other high bits. *)
       match operand (symbols s) (regs (active s)) a with
       | Some v=>if defined v then Some (1,wrap 1%uint63 (raw v)) else None
       | None=>None end
     else None
   | Op_trunc,a::[]|Op_zext,a::[]=>
     if booleanConversion op a then
       option_map (fun z=>(small (bits a),z)) (scalar (symbols s) (regs (active s)) a)
     else None
   | Op_br,a::_|Op_switch,a::_|Op_select,a::_=>
     match scalar (symbols s) (regs (active s)) a with
     | Some v=>Some (small (bits a),v)
     | None=>None end
   | _,_=>None end
 | None=>None end.
Definition control_dec (x y:option (nat*Z)):{x=y}+{x<>y}.
Proof. repeat decide equality. Defined.
Fixpoint coordinatesAt (series:list (Id*list Id)) loc :=
 match series with
 | []=>[]
 | (site,widths)::rest=>if I.eqb site loc then widths else coordinatesAt rest loc end.
Fixpoint vectorAt (rs:Registers) (slot:Id) (widths:list Id):option (list Z) :=
 match widths with
 | []=>Some []
 | w::tail=>match lookup rs slot,vectorAt rs (I.add slot 1%uint63) tail with
   | Some v,Some vs=>if defined v then Some (wrap w (raw v)::vs) else None
   | _,_=>None end end.
(* A non-void return has no sret parameter. Its one measured word
   must be resolved from the return instruction in this frame. *)
Definition resultOperand p pos :=
 match fetch p pos with
 | Some i=>match opcode i,args i with
   | Op_ret,a::[]=>Some a
   | _,_=>None end
 | None=>None end.
Definition observedArguments p s :=
 let widths:=coordinatesAt (channels p) (pc s) in
 match widths with
 | []=>match fetch p (pc s) with
   | Some i=>match opcode i with
     | Op_tls=>option_map (fun z=>z::[]) (threadAddress s i)
     | _=>Some [] end
   | None=>None end
 | w::tail=>match resultOperand p (pc s) with
   | None=>vectorAt (regs (active s)) 1%uint63 widths
   | Some a=>match tail with
     | []=>if I.eqb w (bits a) then
         option_map (fun v=>v::[]) (scalar (symbols s) (regs (active s)) a)
       else None
     | _=>None end
   end end.
Definition agrees {D} p s (x:Step D) :=
 location x=small (pc s) /\ control x=operandObserved p s /\
 observedArguments p s=Some (bindings x).
Definition checkStep {D} p s (x:Step D):{agrees p s x}+{~agrees p s x}.
Proof.
 unfold agrees. destruct (nat_dec (location x) (small (pc s))),
   (control_dec (control x) (operandObserved p s)),
   (option_dec wire_dec (observedArguments p s) (Some (bindings x)));intuition.
Defined.
(* Invariant-start tokens without uses have no matching end. For those
   ranges compare every subsequent native memory observation, including
   the call itself and all ordinary and exceptional continuations. *)
Definition matchesPin (h:Heap) (v:Pin):=
 match frozenBytes h (pinnedAddress v) (pinnedSize v) with
 | Some bytes_=>if sameValue bytes_ (pinnedBytes v) then true else false
 | None=>false end.
Fixpoint consistentUntilEnd {D} v (xs:list (Step D)):bool:=
 match xs with
 | []=>true
 | a::t=>andb (matchesPin (nativeHeap a) v) (consistentUntilEnd v t) end.
Definition preserved {D} (v:Pin) (xs:list (Step D)):=
 forall a,member a xs->frozenBytes (nativeHeap a) (pinnedAddress v) (pinnedSize v)=Some (pinnedBytes v).
Lemma stableThrough {D} v (xs:list (Step D)):
 consistentUntilEnd v xs=true->preserved v xs.
Proof.
 induction xs as [|x t IH];[intros _ a F;contradiction|].
 cbn [consistentUntilEnd]. unfold matchesPin at 1.
 destruct (frozenBytes _ _ _) as [value_|] eqn:E;[|discriminate].
 destruct (sameValue _ _) as [A|];[|discriminate].
 intros H a [B|B];[now rewrite B,E,A|exact (IH H a B)].
Qed.
Definition pinGuard {D} p s (xs:list (Step D)):=
 match fetch p (pc s) with
 | Some op=>match opcode op with
   | Op_protect=>match pinAt s op with Some v=>consistentUntilEnd v xs|None=>false end
   | _=>true end
 | None=>false end.
Definition observedPin {D} p s (xs:list (Step D)):=
 forall i,fetch p (pc s)=Some i->opcode i=Op_protect->
 exists v,pinAt s i=Some v /\ preserved v xs.
Lemma checkedPin {D} p s (xs:list (Step D)):pinGuard p s xs=true->observedPin p s xs.
Proof.
 unfold pinGuard,observedPin. intros E i F H. rewrite F,H in E.
 destruct (pinAt _ _) as [v|];[|discriminate].
 exists v. split;[reflexivity|now apply stableThrough].
Qed.
Lemma address_equal p q:Z.eqb p q=true->p=q.
Proof.
 assert (positive_equal:forall a b,PosDef.Pos.eqb a b=true->a=b).
 { induction a;destruct b;cbn;intros E;try discriminate;try reflexivity;f_equal;auto. }
 destruct p,q;cbn;intros E;try discriminate;try reflexivity;f_equal;auto.
Qed.
(* Compare memory by effective bytes. Histories may contain shadowed
   writes and distinct orderings of independent byte updates. Proving
   agreement only on the interpreter's addresses would miss new writes. *)
Definition blankByte:=value Z0 (mask 8%uint63).
Fixpoint agreesOn (xs ys keys:Data):bool:=
 match keys with
 | []=>true
 | (p,_)::rest=>if sameValue (fetchByte xs p) (fetchByte ys p)
                then agreesOn xs ys rest else false end.
Lemma bytewise xs ys keys:agreesOn xs ys keys=true->forall p,
 fetchByte xs p=fetchByte ys p \/ fetchByte keys p=blankByte.
Proof.
 induction keys as [|[q byte_] tail IH];intros T p;[right;reflexivity|].
 cbn [agreesOn] in T. destruct (sameValue _ _) as [E|];[|discriminate].
 cbn [fetchByte]. destruct (Z.eqb p q) eqn:Eq.
 - apply address_equal in Eq. subst p. now left.
 - exact (IH T p).
Qed.
Definition sameData xs ys:=andb (agreesOn xs ys xs) (agreesOn xs ys ys).
Lemma data_read xs ys:sameData xs ys=true->forall cursor count,
 loadBytes xs cursor count=loadBytes ys cursor count.
Proof.
 unfold sameData. destruct (agreesOn xs ys xs) eqn:X;[|discriminate].
 cbn [andb]. intro Y.
 assert (B:forall p,fetchByte xs p=fetchByte ys p).
 { intro p. destruct (bytewise _ _ _ X p),(bytewise _ _ _ Y p);congruence. }
 intros c n. revert c. induction n;[reflexivity|].
 intro p. cbn [loadBytes]. now rewrite IHn,B.
Qed.
Definition ownership r:=(base r,extent r,alive r,owner r,provenance r).
Definition ownershipDec x y:{ownership x=ownership y}+{ownership x<>ownership y}.
Proof. repeat decide equality. Defined.
Fixpoint sameRegions xs ys:bool:=
 match xs,ys with
 | [],[]=>true
 | a::t,b::u=>if ownershipDec a b then
     andb (sameData (data a) (data b)) (sameRegions t u) else false
 | _,_=>false end.
Definition selectedBytes rs at_ width_:=
 option_map (fun r=>loadBytes (data r) at_ (small width_)) (locate rs at_ (unsigned width_)).
Lemma region_reads xs:forall ys,sameRegions xs ys=true->
 map ownership xs=map ownership ys /\
 forall at_ width_,selectedBytes xs at_ width_=selectedBytes ys at_ width_.
Proof.
 induction xs as [|a t IH];intros [|b u];cbn [sameRegions];try discriminate.
 { intro. split;reflexivity. }
 destruct (ownershipDec a b) as [E|];[|discriminate].
 destruct (sameData (data a) (data b)) eqn:Data_;[|discriminate].
 cbn [andb]. intro K. destruct (IH _ K) as [Same L].
 split;[cbn [map];now rewrite Same,E|].
 intros at_ width_. unfold ownership in E. injection E as A B C _ _.
 unfold selectedBytes. cbn [locate]. unfold contains. rewrite A,B,C.
 destruct (andb _ _);[|apply L].
 cbn [option_map]. now rewrite (data_read _ _ Data_).
Qed.
Definition matchHeap a b :=
 andb (same z_dec (fresh a) (fresh b)) (sameRegions (regions a) (regions b)).
Definition memoryImage a b :=
 fresh a=fresh b /\ map ownership (regions a)=map ownership (regions b) /\
 (forall addr w alignment,load a addr w alignment=load b addr w alignment) /\
 forall p env addr w alignment,readAt p env a addr w alignment=readAt p env b addr w alignment.
Theorem memory_reads a b:matchHeap a b=true->memoryImage a b.
Proof.
 unfold matchHeap,same. destruct (z_dec _ _) as [F|];[|discriminate].
 cbn [andb]. intro K. destruct (region_reads _ _ K) as [L Q].
 assert (loads:forall addr w alignment,load a addr w alignment=load b addr w alignment).
 { intros addr w alignment. specialize (Q addr (Memory.bytes w)).
   unfold selectedBytes in Q. unfold load. cbv zeta.
   destruct (locate (regions a) _ _),(locate (regions b) _ _);cbn [option_map] in Q;
     try discriminate;try reflexivity. now injection Q as ->. }
 split;[exact F|]. split;[exact L|]. split;[exact loads|].
 intros p env addr w alignment. unfold readAt. now rewrite loads.
Qed.
Definition confirmMemory h r :=
 match r with
 | Next t=>if matchHeap (ram t) h then Next t else Unresolved
 | _=>r end.
Lemma memory_next h r t:confirmMemory h r=Next t->r=Next t /\ memoryImage (ram t) h.
Proof.
 destruct r as [s| |];try discriminate. cbn [confirmMemory].
 destruct (matchHeap _ _) eqn:M;[|discriminate]. injection 1 as <-.
 split;[reflexivity|now apply memory_reads].
Qed.
Definition mismatch {D} p s (x:Step D) tail:=
 if checkStep p s x then
   if pinGuard p s (x::tail) then confirmMemory (nativeHeap x) (enact p s (emit x)) else Unresolved
 else Unresolved.
Fixpoint firstStop {D} p s (xs:list (Step D)) (n:nat):option nat:=
 match xs with
 | []=>Some n
 | x::rest=>match mismatch p s x rest with
   | Next t=>firstStop p t rest (S n)
   | Finish _=>match rest with []=>None|_=>Some (S n) end
   | Unresolved=>Some n end end.
Fixpoint watched {D} p s (xs:list (Step D)):Prop:=
 match xs with []=>True|a::t=>
 observedPin p s xs /\
 match enact p s (emit a) with Next u=>memoryImage (ram u) (nativeHeap a) /\ watched p u t
 | Finish _=>True | Unresolved=>False end end.
Lemma watched_all {D} p (xs:list (Step D)):forall s n,
 firstStop p s xs n=None->watched p s xs.
Proof.
 induction xs as [|a t IH];intros s n;[discriminate|].
 cbn [firstStop watched]. unfold mismatch. destruct (checkStep _ _ _);[|discriminate].
 destruct (pinGuard p s (a::t)) eqn:C;[|discriminate].
 destruct (enact p s (emit a)) as [u|b|];cbn [confirmMemory];try discriminate.
 - destruct (matchHeap _ _) eqn:Guard;[|discriminate]. intro H.
   split;[now apply checkedPin|]. split;[now apply memory_reads|now apply (IH _ _ H)].
 - intro H;split;[now apply checkedPin|trivial].
Qed.
Inductive synchronized {D} (p:Program):State->list (Step D)->bool->Prop:=
 | syncDone s x b:agrees p s x->transition p s (Finish b)->
     enact p s (emit x)=Finish b->synchronized p s (x::[]) b
 | syncNext s x t xs b:agrees p s x->transition p s (Next t)->
     enact p s (emit x)=Next t->synchronized p t xs b->
     synchronized p s (x::xs) b.
Lemma lockstep {D} p (xs:list (Step D)):forall s n,firstStop p s xs n=None ->
 exists b,synchronized p s xs b.
Proof.
 induction xs as [|x xs IH];intros s n H;[discriminate|].
 cbn [firstStop mismatch] in H. unfold mismatch in H.
 destruct (checkStep p s x) as [A|A];[|discriminate].
 destruct (pinGuard _ _ _);[|discriminate].
 destruct (enact p s (emit x)) as [t|b|] eqn:E;[| |discriminate].
 - cbn [confirmMemory] in H. destruct (matchHeap _ _) in H;[|discriminate].
   destruct (IH _ _ H) as [r R]. exists r.
   eapply syncNext;[exact A| |exact E|exact R].
   rewrite <-E. apply enact_sound. rewrite E. discriminate.
 - destruct xs;[|discriminate]. exists b. apply syncDone;[exact A| |exact E].
   rewrite <-E. apply enact_sound. rewrite E. discriminate.
Qed.
Lemma synchronized_path {D} p s (xs:list (Step D)) b:
 synchronized p s xs b -> plays p s (map emit xs) b.
Proof.
 intro H. induction H;cbn;[apply playDone|eapply playNext];eassumption.
Qed.

(* A failed step is localized by the length of its synchronized prefix.
   The witness is independent of both the decoder result and any boolean
   returned by the comparator. *)
Inductive prefixFailure {D} (p:Program):State->list (Step D)->nat->nat->Prop:=
 | missing s n:prefixFailure p s [] n n
 | badStep s x xs n:mismatch p s x xs=Unresolved->prefixFailure p s (x::xs) n n
 | overrun s x y ys n b:mismatch p s x (y::ys)=Finish b->
    prefixFailure p s (x::y::ys) n (S n)
 | prior s x t xs n k:agrees p s x->transition p s (Next t)->
    enact p s (emit x)=Next t->memoryImage (ram t) (nativeHeap x)->prefixFailure p t xs (S n) k->
    prefixFailure p s (x::xs) n k.
Lemma shortest {D} p (xs:list (Step D)):forall s n k,
 firstStop p s xs n=Some k->prefixFailure p s xs n k.
Proof.
 induction xs as [|x xs IH];intros s n k E;cbn [firstStop] in E.
 - inversion E;constructor.
 - destruct (mismatch p s x xs) as [t|b|] eqn:K.
   + unfold mismatch in K. destruct (checkStep p s x) as [A|];[|discriminate].
     destruct (pinGuard _ _ _) in K;[|discriminate].
     apply memory_next in K as [K Verified].
     eapply prior;[exact A| |exact K|exact Verified|now apply IH].
     rewrite <-K. apply enact_sound. rewrite K;discriminate.
   + destruct xs;[discriminate|]. inversion E;subst. eapply overrun;eassumption.
   + inversion E;subst. now apply badStep.
Qed.

Definition syncPoint {D} p (a:InvocationPair D) :=
 firstStop p (initial (entryData (receiptOf a))) (chronology a) O.
Definition aligned {D} p (a:InvocationPair D) :=
 match syncPoint p a with None=>true|_=>false end.
Definition nativeBinding {D} plan (a:InvocationPair D) :=
 match outputField (observed a) with
 | Some f=>access (decodedPC plan) (decodedReg plan) (stamp f) (object f)::[]
 | None=>[] end.

Fixpoint knownReturn n xs :=
 match xs with []=>false|x::t=>if nat_dec x n then true else knownReturn n t end.
Definition binds {A} reg (args:list Z) (v:option (Field A)) (start:nat)
  (sites:list nat) (status:option nat) :=
 match argument args reg,v,status with
 | Some obj,Some f,Some n=>andb (complete f)
   (andb (same z_dec obj (object f))
   (andb (same nat_dec start (stamp f))
   (andb (same nat_dec n (observedSite f)) (knownReturn n sites))))
 | _,_,_=>false end.
Definition spanEnd {D} offset (xs:list (Step D)):=offset+Datatypes.length xs.
Definition portsMatch {A D W} port (call:Invocation D) doc wire (offset:nat)
 (first:option (Field A)) (last:option (Field W)) :=
 binds doc (argumentsAtEntry call) first offset (bodyStart port::[]) (Some (bodyStart port))::
 binds wire (slotsAfter port (argumentsAtEntry call) (returnedAddress call)) last (spanEnd offset (body call))
       (returns port) (returnSite call)::[].
Definition obligationsAt {D} ports (a:InvocationPair D) :=
 let w:=writer ports in let r:=reader ports in let out:=observed a in
 let n:=spanEnd 0 (lead a) in
 let issued:=portsMatch w (encodeCall a) (documentArgument w) (wireArgument w) n
               (inputField out) (wireOut out) in
 let received:=portsMatch r (decodeCall a) (wireArgument r) (documentArgument r)
               (spanEnd (spanEnd n (body (encodeCall a))) (between a))
               (wireIn out) (outputField out) in
 negb (interrupted out)::issued++received.
Fixpoint gateList {P} (checks:list bool) (k:nat) (r:ProofOf P) :ProofOf P:=
 match checks with
 | []=>r
 | b::xs=>guard k b (gateList xs (S k) r) end.
Lemma gateList_out {P} checks k (r:ProofOf P):
 satisfies (frontier (gateList checks k r))->satisfies (frontier r).
Proof.
 revert k. induction checks;intros k H;[exact H|].
 apply guard_inv in H. exact (IHchecks _ (proj2 H)).
Qed.
Definition requireEvidence {P:Prop} (checks:list bool) (r:ProofOf P) :=
 gateList checks (Datatypes.length (keys r)) r.
Definition extend {A:Type} (dec:forall a b:A,{a=b}+{a<>b}) {x y:A}
 (r:ProofOf (x=y)) (z:A):ProofOf (x=z):=
 relay dec r (pending (Datatypes.length (keys r)) (y=z) (dec _ _)).
Lemma extension_out {A} dec {x y:A} (r:ProofOf (x=y)) z:
 satisfies (frontier (extend dec r z))->satisfies (frontier r).
Proof. unfold extend,relay;intro H. apply parts in H. exact (proj1 H). Qed.
Definition bindValue {A} (dec:forall a b:A,{a=b}+{a<>b}) (a b:option A) :=
 match a,b with Some x,Some y=>same dec x y|_,_=>false end.

(* Number of outer cut points passed in a dynamic prefix. A callback
   can only advance the frontier when it reaches the next actual PC. *)
Fixpoint rankOf {D} (cuts:list Id) (xs:list (Step D)) (n:nat):nat:=
 match n,cuts,xs with
 | S m,c::cs,x::tail=>
    if nat_dec (location x) (small c) then S (rankOf cs tail m)
    else rankOf cuts tail m
 | _,_,_=>0 end.
Lemma rankBound {D} n (xs:list (Step D)) cuts:
 rankOf cuts xs n<=Datatypes.length cuts.
Proof.
 revert xs cuts. induction n;intros [|x xs] [|c cs];cbn [rankOf Datatypes.length];
 try solve [apply le_0_n].
 destruct (nat_dec _ _);[apply le_n_S,IHn|exact (IHn xs (c::cs))].
Qed.
Definition atRank {D} p cuts (a:InvocationPair D) i:bool:=
 match syncPoint p a with
 | None=>true
 | Some n=>if nat_dec i (rankOf cuts (chronology a) n) then false else true end.
Fixpoint windows {D} p (a:InvocationPair D) cuts n i:list bool:=
 match n with
 | O=>atRank p cuts a i::[]
 | S m=>atRank p cuts a i::windows p a cuts m (S i) end.
Definition windowsFor {D} p plan (a:InvocationPair D) :=
 let cuts:=prefix plan++suffix plan in
 windows p a cuts (Datatypes.length cuts) 0.

Lemma allWindows {D P} p (a:InvocationPair D) cuts n i k (sub:ProofOf P):
 satisfies (frontier (gateList (windows p a cuts n i) k sub))->
 forall j,j<=n->atRank p cuts a (i+j)=true.
Proof.
 revert k i. induction n as [|n IH];intros k i H j Q;
 cbn [windows gateList] in H;apply guard_inv in H;destruct H as [B H].
 - inversion Q;subst. replace (i+0) with i by (clear;induction i;cbn;congruence). exact B.
 - destruct j.
   + replace (i+0) with i by (clear;induction i;cbn;congruence). exact B.
   + rewrite <-plus_n_Sm.
     apply (IH _ _ H). now apply le_S_n.
Qed.
Lemma alignedWindows {D P} p plan (a:InvocationPair D) k (sub:ProofOf P):
 satisfies (frontier (gateList (windowsFor p plan a) k sub))->syncPoint p a=None.
Proof.
 unfold windowsFor. intro H. destruct (syncPoint p a) as [n|] eqn:E;[|reflexivity].
 pose proof (allWindows _ _ _ _ _ _ _ H _ (rankBound n (chronology a) _)) as Z.
 cbn [Nat.add] in Z. unfold atRank in Z. rewrite E in Z.
 destruct (nat_dec _ _) in Z;congruence.
Qed.
Lemma failingCheck {P} checks k (sub:ProofOf P):
 member false checks->exists n,failed (frontier (gateList checks k sub)) n.
Proof.
 revert k. induction checks as [|b xs IH];intros k M;[contradiction|].
 cbn [gateList]. destruct b.
 - destruct M as [X|M];[discriminate|].
   destruct (IH (S k) M) as [n [Q [J N]]].
   exists n,(restricted true Q). split;[right|intros K;apply N;now apply K].
   change (member (n,restricted true Q)
      (map (fun f:Formula=>(fst f,restricted true (snd f))) (frontier (gateList xs (S k) sub)))).
   revert J. generalize (frontier (gateList xs (S k) sub)). intro fs.
   induction fs as [|u fs T];cbn;[tauto|].
   intros [E|R];[subst;now left|right;now apply T].
 - exists k,(false=true). split;[now left|discriminate].
Qed.
Lemma someWindow {D} p plan (a:InvocationPair D) n:
 syncPoint p a=Some n->member false (windowsFor p plan a).
Proof.
 intro E. unfold windowsFor.
 assert (Z:forall cuts m i j,j<=m->member (atRank p cuts a (i+j)) (windows p a cuts m i)).
 { intros cuts m. induction m;intros i j H;cbn [windows].
   - inversion H;subst. replace (i+0) with i by (clear;induction i;cbn;congruence). now left.
   - destruct j.
     + replace (i+0) with i by (clear;induction i;cbn;congruence). now left.
     + right. rewrite <-plus_n_Sm.
       apply (IHm (S i) j). now apply le_S_n. }
 pose proof (Z (prefix plan++suffix plan) _ 0 _ (rankBound n (chronology a) (prefix plan++suffix plan))) as B.
 cbn [Nat.add] in B. unfold atRank at 1 in B. rewrite E in B.
 destruct (nat_dec _ _) in B;[exact B|congruence].
Qed.

Section Source.
Variable p:Program.
Variable plan:Schedule.
Variable ports:Ports.
Variable D:Type.
Variable dec:forall a b:D,{a=b}+{a<>b}.

(* The observational channel has its own byte storage. The last
   substitution is into a Qt store lookup at the decoder's ABI address,
   never a lookup in the replay log. *)
Definition sourceProof (d:D) (a:InvocationPair D) :=
 let log:=observed a in
 let call:=chainProof p plan D dec d (receiptOf a) (nativeBinding plan a) in
 let export:=extend (option_dec dec) call (unpack (outputField log)) in
 let back:=extend (option_dec dec) export (nativeOutput ports a) in
 let checked:=requireEvidence
     (bindValue dec (Some d) (nativeInput ports a)::
      bindValue dec (nativeInput ports a) (unpack (inputField log))::
      bindValue wire_dec (unpack (wireOut log)) (unpack (wireIn log))::
      obligationsAt ports a) back in
 requireEvidence (windowsFor p plan a) checked.
Definition fixedSource ids := forall d a,keys (sourceProof d a)=ids.
Definition sourceVC k d a :=
 forall P,member (k,P) (frontier (sourceProof d a))->P.
Definition violates ids k d a:=member k ids /\ ~sourceVC k d a.
Lemma allSource ids (fixed:fixedSource ids) d a:
 (forall k,member k ids->sourceVC k d a)->satisfies (frontier (sourceProof d a)).
Proof.
 intros H k Q M. refine (H k _ Q M). rewrite <-(fixed d a).
 now apply (named _ _ Q).
Qed.
Definition sourceFailure ids (fixed:fixedSource ids) d a
 (N:nativeOutput ports a<>Some d):{k:nat|violates ids k d a}.
Proof.
 destruct (explain (sourceProof d a) (fun E=>N (eq_sym E))) as [k F].
 exists k. split.
 - rewrite <-(fixed d a);now apply found.
 - destruct F as [Q [M H]]. intro K. exact (H (K _ M)).
Defined.
Theorem sourceCloses ids (fixed:fixedSource ids) d a:
 (forall k,member k ids->sourceVC k d a) ->
 nativeOutput ports a=Some d /\
 satisfies (frontier (chainProof p plan D dec d (receiptOf a) (nativeBinding plan a))) /\
 exists b,synchronized p (initial (entryData (receiptOf a))) (chronology a) b.
Proof.
 intro H. pose proof (allSource _ fixed _ _ H) as K.
 split;[symmetry;exact (discharge _ K)|].
 unfold sourceProof,requireEvidence in K.
 pose proof (alignedWindows _ _ _ _ _ K) as A.
 pose proof (gateList_out _ _ _ K) as B.
 split.
 - apply gateList_out in B. apply extension_out in B. now apply extension_out in B.
 - exact (lockstep _ _ _ _ A).
Qed.
Theorem trace_alternative ids (fixed:fixedSource ids) d a:
 (exists b,synchronized p (initial (entryData (receiptOf a))) (chronology a) b) \/
 (exists i k,prefixFailure p (initial (entryData (receiptOf a))) (chronology a) 0 i /\
     violates ids k d a).
Proof.
 destruct (syncPoint p a) as [i|] eqn:E.
 - right. unfold syncPoint in E. exists i. pose proof (shortest _ _ _ _ _ E) as F.
   assert (W:exists k,failed (frontier (sourceProof d a)) k).
   { unfold sourceProof,requireEvidence. apply failingCheck. eapply someWindow;exact E. }
   destruct W as [k H]. exists k. split;[exact F|]. split.
   + rewrite <-(fixed d a);now apply found.
   + destruct H as [Q [M N]]. intro C. exact (N (C Q M)).
 - left. exact (lockstep _ _ _ _ E).
Qed.
End Source.

Definition witnessGuard {P} k a (r:ProofOf P)
  (W:{i:nat|failed (frontier r) i}):
  {i:nat|failed (frontier (guard k a r)) i}.
Proof.
 destruct a.
 - destruct (witnessUnder true r W eq_refl) as [i V]. exists i.
   destruct V as [Q [L N]]. exists Q. split;[now right|exact N].
 - exists k,(false=true). split;[now left|discriminate].
Defined.
Fixpoint witnessThrough {P} checks k (r:ProofOf P)
 (W:{i:nat|failed (frontier r) i}):
 {i:nat|failed (frontier (gateList checks k r)) i}.
Proof.
 destruct checks as [|b xs];[exact W|].
 exact (witnessGuard k b _ (witnessThrough _ xs (S k) r W)).
Defined.
Definition missingInput p plan ports D dec ids
 (fixed:fixedSource p plan ports D dec ids) d a
 (N:nativeInput ports a<>Some d):
 {k:nat|violates p plan ports D dec ids k d a}.
Proof.
 assert (B:bindValue dec (Some d) (nativeInput ports a)=false).
 { unfold bindValue,same. destruct (nativeInput ports a) as [v|];[|reflexivity].
   destruct (dec d v);congruence. }
 assert (W:{i:nat|failed (frontier (sourceProof p plan ports D dec d a)) i}).
 { unfold sourceProof,requireEvidence. apply witnessThrough.
   cbn [gateList]. rewrite B.
   match goal with |- {i:nat|failed (frontier (guard ?j false _)) i}=>exists j end.
   exists (false=true). split;[now left|discriminate]. }
 destruct W as [k F]. exists k. split;[rewrite <-(fixed d a);now apply found|].
 destruct F as [Q [J H]]. intro T;exact (H (T Q J)).
Defined.
