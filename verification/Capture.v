(* The in-memory observer channel. This is an untrusted *second*
   measurement. A packet does not provide machine registers, heap effects,
   the reference document or a boolean comparison result. *)
Require Export Forwarding.
Local Open Scope bool_scope.
Definition ByteString:=list Z.
Record Sample:=sample {location_:nat; width_:nat; word_:Z; values_:list Z}.
Record Call:=call {
 function_:nat; first_:nat; past_:nat; returned_:bool;
 entry_:Field ByteString; exit_:Field ByteString
}.
Record Packet:=packet {lost:bool; calls:list Call;
 comparisons:list (Field ByteString*Field ByteString);
 snapshots:list (Field ByteString); steps:list Sample}.
Record Sites:=sites {encodeSite:nat; decodeSite:nat;
 measuredImage:Program; measuredPlan:Schedule; compareSite:nat; measuredWrappers:list Wrapper; commonExits:list nat}.
Fixpoint nth {A:Type} (xs:list A) n:option A :=
 match xs,n with [],_=>None | h::_,O=>Some h | _::t,S k=>nth t k end.

(* Call identity includes the calling instruction. A nested activation at
   another caller does not consume the return of an enclosing activation. *)
Definition calledAt (xs:list Sample) caller (c:Call) :=
 match first_ c with
 | O=>false
 | S n=>match nth xs n with
    | Some i=>same nat_dec (location_ i) caller
    | None=>false end end.
Fixpoint candidates (xs:list Sample) caller cs :=
 match cs with
 | []=>[]
 | c::t=>if calledAt xs caller c then c::candidates xs caller t
         else candidates xs caller t end.
Definition uniqueCall p site :=
 match candidates (steps p) site (calls p) with
 | c::[]=>Some c | _=>None end.
Lemma unique_exact p site c:
 uniqueCall p site=Some c <->candidates (steps p) site (calls p)=c::[].
Proof.
 unfold uniqueCall. destruct (candidates _ _ _) as [|x [|y rest]];split;congruence.
Qed.
Definition matches xs n site :=
 match nth xs n with Some i=>same nat_dec (location_ i) site|None=>false end.
Definition interval xs port c :=
 let a:=entry_ c in let z:=exit_ c in
 returned_ c && complete a && complete z &&
 Nat.ltb (first_ c) (past_ c) &&
 same nat_dec (function_ c) (bodyStart port) &&
 same nat_dec (observedSite a) (function_ c) &&
 knownReturn (observedSite z) (returns port) &&
 same nat_dec (first_ c) (stamp a) &&
 same nat_dec (past_ c) (stamp z) &&
 matches xs (first_ c) (observedSite a) &&
 matches xs (Nat.pred (past_ c)) (observedSite z).
(* Identify all wrappers by the extracted
   addresses, not the user operation or the type of edited contents. *)
Definition knownEntry routes n :=
 knownReturn n (map (fun w=>small (startPC w)) routes) ||
 knownReturn n (map (fun w=>small (entryPC (routeOf w))) routes).
Fixpoint entryVisits routes pos xs:list (nat*nat) :=
 match xs with []=>[] | s::t=>
 let rest:=entryVisits routes (S pos) t in
 if knownEntry routes (location_ s) then (pos,location_ s)::rest else rest end.
Fixpoint receipts routes cs :=
 match cs with []=>[] | c::t=>
 let rest:=receipts routes t in
 if knownEntry routes (function_ c) then (first_ c,function_ c)::rest else rest end.
Definition sequence_dec (a b:list (nat*nat)):{a=b}+{a<>b}.
Proof. repeat decide equality. Defined.
Definition hasEntries routes p :=
 same sequence_dec (entryVisits routes O (steps p)) (receipts routes (calls p)).
Fixpoint routeAt routes n :=
 match routes with []=>None|w::rest=>
 if nat_dec n (small (startPC w)) then Some w else routeAt rest n end.
Fixpoint returning xs past site :=
 match xs with []=>[]|c::rest=>
 let tail:=returning rest past site in
 if same nat_dec (past_ c) past && same nat_dec (function_ c) site then c::tail else tail end.
Definition childOf p w c :=
 match returning (calls p) (Nat.pred (past_ c)) (small (entryPC (routeOf w))) with
 | child::[]=>Some child | _=>None end.

(* Validate the full formal vector against measured shape. Values are
   additionally checked by checkStep against the independent machine. *)
Definition vectorShape img pos sample :=
 same nat_dec (location_ sample) (small pos) &&
 same nat_dec (Datatypes.length (values_ sample))
              (Datatypes.length (coordinatesAt (channels img) pos)).
Definition endpoint p img pos cs c :=
 let result:=exit_ c in
 match nth (steps p) (first_ c), nth (steps p) (Nat.pred (past_ c)) with
 | Some a,Some z=>
    returned_ c && complete result && Nat.ltb (first_ c) (past_ c) &&
    same nat_dec (function_ c) (small pos) &&
    same nat_dec (stamp (entry_ c)) (first_ c) &&
    same nat_dec (observedSite (entry_ c)) (function_ c) &&
    same nat_dec (stamp result) (past_ c) &&
    knownReturn (observedSite result) cs &&
    same nat_dec (location_ z) (observedSite result) && vectorShape img pos a &&
    same (option_dec z_dec) (argument (values_ a) O) (Some (object result)) &&
    same wire_dec (values_ z) (object result::[])
 | _,_=>false end.
(* The wrapper and the loop have separate temporary blocks. The
   address of each first source operand is checked in its own activation.
   The value projection must agree even when those addresses differ. *)
Definition observedInput p c :=
 match nth (steps p) (first_ c),bytes (entry_ c) with
 | Some actual,_::_=>complete (entry_ c) &&
     same (option_dec z_dec) (argument (values_ actual) (S O)) (Some (object (entry_ c)))
 | _,_=>false end.
Definition supplied p c :=
 exists actual,nth (steps p) (first_ c)=Some actual /\ complete (entry_ c)=true /\
     bytes (entry_ c)<>[] /\ argument (values_ actual) (S O)=Some (object (entry_ c)).
Definition sameInputs p parent child :=
 observedInput p parent && observedInput p child &&
 same wire_dec (bytes (entry_ child)) (bytes (entry_ parent)).
Definition sharedInputs p parent child :=
 supplied p parent /\ supplied p child /\ bytes (entry_ child)=bytes (entry_ parent).
Definition consistent p config w c child :=
 let path:=routeOf w in
 endpoint p (measuredImage config) (startPC w) (small (resumePC path)::[]) c &&
 endpoint p (measuredImage config) (entryPC path) (commonExits config) child &&
 Nat.ltb (first_ c) (first_ child) && calledAt (steps p) (small (issuePC path)) child &&
 same nat_dec (S (past_ child)) (past_ c) &&
 sameInputs p c child &&
 same z_dec (object (exit_ child)) (object (exit_ c)) &&
 same wire_dec (bytes (exit_ child)) (bytes (exit_ c)).
Fixpoint parentCalls config child cs :=
 match cs with []=>[]|c::tail=>
 let rest:=parentCalls config child tail in
 match routeAt (measuredWrappers config) (function_ c) with
 | None=>rest
 | Some w=>if same nat_dec (S (past_ child)) (past_ c) &&
               same nat_dec (function_ child) (small (entryPC (routeOf w)))
            then c::rest else rest end end.
Definition belongs p config c :=
 if knownEntry (measuredWrappers config) (function_ c) then
 match parentCalls config c (calls p) with _::[]=>true | _=>false end
 else true.
Definition checkCall p config c :=
 match routeAt (measuredWrappers config) (function_ c) with
 | None=>belongs p config c
 | Some w=>match childOf p w c with
   | None=>false
   | Some child=>consistent p config w c child end end.
Fixpoint firstInvalid p config cs :=
 match cs with []=>None | c::tail=>
 if checkCall p config c then firstInvalid p config tail else Some (first_ c) end.
Definition audited p config :=
 hasEntries (measuredWrappers config) p &&
 match firstInvalid p config (calls p) with None=>true | _=>false end.

Lemma andb_proj a b:andb a b=true->a=true /\ b=true.
Proof. destruct a,b;cbn;intuition discriminate. Qed.
Lemma audited_calls p config cs:
 firstInvalid p config cs=None ->forall c,member c cs->checkCall p config c=true.
Proof.
 induction cs as [|x xs IH];[intros _ c F;contradiction|].
 cbn [firstInvalid member]. destruct (checkCall p config x) eqn:E;[|discriminate].
 intros H c [A|A];[now subst c|now apply IH].
Qed.
Lemma supplied_value p c:observedInput p c=true -> supplied p c.
Proof.
 unfold observedInput,supplied.
 destruct (nth (steps p) (first_ c)) as [actual|];[|discriminate].
 destruct (bytes (entry_ c));[discriminate|].
 intros [A B]%andb_proj. exists actual. split;[reflexivity|]. split;[exact A|].
 split;[discriminate|exact (same_yes _ _ _ B)].
Qed.
Lemma shared p parent child:sameInputs p parent child=true -> sharedInputs p parent child.
Proof.
 intros [[A B]%andb_proj E]%andb_proj.
 exact (conj (supplied_value _ _ A) (conj (supplied_value _ _ B) (same_yes _ _ _ E))).
Qed.
Theorem audited_results p config:
 audited p config=true->
 entryVisits (measuredWrappers config) O (steps p)=receipts (measuredWrappers config) (calls p) /\
 forall c w,member c (calls p)->routeAt (measuredWrappers config) (function_ c)=Some w->
 exists child,childOf p w c=Some child /\ consistent p config w c child=true /\
 sharedInputs p c child /\ object (exit_ child)=object (exit_ c) /\ bytes (exit_ child)=bytes (exit_ c).
Proof.
 unfold audited,hasEntries. destruct (same sequence_dec _ _) eqn:E;[|discriminate].
 intro OK. split;[exact (same_yes _ _ _ E)|]. intros c w M F.
 destruct (firstInvalid p config (calls p)) eqn:L;[discriminate|].
 pose proof (audited_calls p config _ L c M) as K.
 unfold checkCall in K;rewrite F in K. destruct (childOf p w c) as [child|];[|discriminate].
 exists child;split;[reflexivity|]. split;[exact K|].
 unfold consistent in K.
 apply andb_proj in K. destruct K as [K B].
 apply andb_proj in K. destruct K as [K A].
 apply andb_proj in K. split;[exact (shared _ _ _ (proj2 K))|].
 split;[exact (same_yes _ _ _ A)|exact (same_yes _ _ _ B)].
Qed.
(* The direct caller observes both operands before control is handed
   over. The documents may be completely different and the call may fail. *)
Definition boundPair config p r :=
 match comparisons p with
 | (l,h)::[]=>
    complete l && complete h && same nat_dec (stamp l) (stamp h) &&
    same nat_dec (observedSite l) (compareSite config) &&
    same nat_dec (observedSite h) (compareSite config) &&
    Nat.ltb (past_ r) (stamp l) &&
    matches (steps p) (Nat.pred (stamp l)) (compareSite config)
 | _=>false end.
(* The two traces of an address are different LLVM operands. At a
   structure return the original slot must survive the call. A direct
   pointer result is read from ret, never from the receiver register. *)
Definition inputSlot port :=
 if returnsDocument port then wireArgument port else documentArgument port.
Definition boundSlots p port c :=
 match nth (steps p) (first_ c), nth (steps p) (Nat.pred (past_ c)) with
 | Some a,Some z=>
   same (option_dec z_dec) (argument (values_ a) (inputSlot port)) (Some (object (entry_ c))) &&
   same wire_dec (values_ z) (object (exit_ c)::[]) &&
   (if returnsDocument port then true else
      same (option_dec z_dec) (argument (values_ a) (wireArgument port)) (Some (object (exit_ c))))
 | _,_=>false end.
Definition locatedSlots p port c :=
 exists a z,nth (steps p) (first_ c)=Some a /\ nth (steps p) (Nat.pred (past_ c))=Some z /\
   argument (values_ a) (inputSlot port)=Some (object (entry_ c)) /\
   values_ z=object (exit_ c)::[] /\
   (returnsDocument port=false->argument (values_ a) (wireArgument port)=Some (object (exit_ c))).
Lemma bound_locations p port c:boundSlots p port c=true->locatedSlots p port c.
Proof.
 unfold boundSlots,locatedSlots.
 destruct (nth _ _) as [a|];[|discriminate].
 destruct (nth _ _) as [z|];[|discriminate].
 intro E. destruct (andb_proj _ _ E) as [M N].
 destruct (andb_proj _ _ M) as [L R]. exists a,z.
 split;[reflexivity|]. split;[reflexivity|].
 split;[exact (same_yes _ _ _ L)|]. split;[exact (same_yes _ _ _ R)|].
 intro H. rewrite H in N. exact (same_yes _ _ _ N).
Qed.
Definition snapshotsAt p config w r :=
 let plan:=measuredPlan config in
 match snapshots p with
 | a::b::[]=>
   complete a && complete b &&
   same nat_dec (observedSite a) (small (inputPC plan)) &&
   same nat_dec (observedSite b) (small (decodedPC plan)) &&
   matches (steps p) (stamp a) (observedSite a) && matches (steps p) (stamp b) (observedSite b) &&
   Nat.ltb (stamp a) (first_ w) && same nat_dec (past_ r) (stamp b)
 | _=>false end.
Definition ordered p abi config w r :=
 negb (lost p) && interval (steps p) (writer abi) w &&
 interval (steps p) (reader abi) r && Nat.ltb (past_ w) (first_ r) && boundPair config p r && snapshotsAt p config w r &&
 (boundSlots p (writer abi) w && boundSlots p (reader abi) r) && audited p config.
Definition pair p abi sites :=
 match uniqueCall p (encodeSite sites),uniqueCall p (decodeSite sites) with
 | Some w,Some r=>if ordered p abi sites w r then Some (w,r) else None
 | _,_=>None end.
Theorem pair_exact p abi sites w r:
 pair p abi sites=Some (w,r) <->
 candidates (steps p) (encodeSite sites) (calls p)=w::[] /\
 candidates (steps p) (decodeSite sites) (calls p)=r::[] /\ ordered p abi sites w r=true.
Proof.
 unfold pair. split.
 - destruct (uniqueCall p (encodeSite sites)) as [u|] eqn:A;try discriminate.
   destruct (uniqueCall p (decodeSite sites)) as [v|] eqn:B;try discriminate.
   destruct (ordered p abi sites u v) eqn:C;try discriminate. intro E. inversion E;subst.
   split;[now apply unique_exact|]. split;[now apply unique_exact|assumption].
 - intros [A [B C]]. apply unique_exact in A,B. now rewrite A,B,C.
Qed.
Theorem pair_audit p abi config w r:
 pair p abi config=Some (w,r)->audited p config=true.
Proof.
 intro J. apply pair_exact in J. destruct J as [_ [_ T]].
 unfold ordered in T. exact (proj2 (andb_proj _ _ T)).
Qed.
Theorem pair_bindings p abi config w r:pair p abi config=Some (w,r)->
 locatedSlots p (writer abi) w /\ locatedSlots p (reader abi) r.
Proof.
 intro H. apply pair_exact in H. destruct H as [_ [_ T]]. unfold ordered in T.
 pose proof (proj2 (andb_proj _ _ (proj1 (andb_proj _ _ T)))) as B.
 destruct (andb_proj _ _ B) as [L R]. exact (conj (bound_locations _ _ _ L) (bound_locations _ _ _ R)).
Qed.
Theorem failed_audit p abi config:
 audited p config=false->pair p abi config=None.
Proof.
 intro T. destruct (pair p abi config) as [[w r]|] eqn:L;[|reflexivity].
 apply pair_audit in L. congruence.
Qed.
Definition fields w r:=observations ByteString
  (Some (entry_ w)) (Some (exit_ r)) (Some (exit_ w)) (Some (entry_ r)) false.

Definition controlOf i:=match width_ i with O=>None|S _=>Some (width_ i,word_ i) end.
Definition stampOf (i:Sample):=(location_ i,controlOf i,values_ i).
Definition signature {D} (x:Step D):=(location x,control x,bindings x).
Definition mark_dec (a b:nat*option (nat*Z)*list Z):{a=b}+{a<>b}.
Proof. repeat decide equality. Defined.
Fixpoint tracks {D} xs (ys:list (Step D)):bool :=
 match xs,ys with
 | [],[]=>true
 | x::t,y::u=>if mark_dec (stampOf x) (signature y) then tracks t u else false
 | _,_=>false end.
Theorem tracks_exact {D} xs (ys:list (Step D)):
 tracks xs ys=true <->map stampOf xs=map signature ys.
Proof.
 revert ys. induction xs as [|x xs IH];intros [|y ys];cbn [tracks map];
 try solve [split;congruence].
 destruct (mark_dec (stampOf x) (signature y)) as [E|N].
 - rewrite E. destruct (IH ys) as [F B]. split;[intro H;rewrite (F H);reflexivity|intro H;apply B;now injection H].
 - split;[discriminate|intro H;exfalso;apply N;exact (f_equal (fun l=>match l with x::_=>x|_=>stampOf x end) H)].
Qed.

(* Separation of traces is total, including invalid indexes. The inverse
   direction proves the partition does not discard or duplicate an event. *)
Fixpoint cut {A:Type} n (xs:list A):list A*list A :=
 match n,xs with
 | O,_|_,[] =>([],xs)
 | S i,x::t=>let '(l,r):=cut i t in (x::l,r) end.
Lemma cut_exact {A} n (xs:list A):
 fst (cut n xs)++snd (cut n xs)=xs.
Proof.
 revert xs. induction n;intros [|x t];try reflexivity.
 cbn [cut]. specialize (IHn t). destruct (cut n t);cbn in *;congruence.
Qed.
Definition slices (xs:list Sample) w r :=
 let '(a,s):=cut (first_ w) xs in
 let '(b,s):=cut (past_ w-first_ w) s in
 let '(c,s):=cut (first_ r-past_ w) s in
 let '(d,e):=cut (past_ r-first_ r) s in (a,b,c,d,e).
Theorem partition xs w r:
 let '(a,b,c,d,e):=slices xs w r in a++b++c++d++e=xs.
Proof.
 unfold slices. repeat match goal with
 | |-context [cut ?n ?s]=>pose proof (cut_exact n s);destruct (cut n s)
 end. cbn [fst snd] in *. congruence.
Qed.

Definition operandData (s:State) i:option (Z*Z):=
 match args i with
 | _::l::r::[]=>
   let read:=scalar (symbols s) (regs (active s)) in
   match read l,read r with Some a,Some b=>Some (a,b)|_,_=>None end
 | _=>None end.
Definition pairValues (r:Cursor ByteString) p plan l h :=
 match comparator p plan with
 | None=>false
 | Some i=>match operandData (now r) i,readBinding p plan r with
   | Some (a,b),Some (u,v)=>
     same nat_dec (S (Datatypes.length (past r))) (stamp l) &&
     same z_dec a (object l) && same z_dec b (object h) &&
     same wire_dec u (bytes l) && same wire_dec v (bytes h)
   | _,_=>false end end.
Definition matchesCall vm schedule_ a p :=
 match comparisons p,advance vm (prefix schedule_) (start a) with
 | (l,h)::[],Some r=>pairValues r vm schedule_ l h
 | _,_=>false end.
Lemma call_values vm schedule_ a p:
 matchesCall vm schedule_ a p=true->
 exists l h r,comparisons p=(l,h)::[] /\
 advance vm (prefix schedule_) (start a)=Some r /\
 readBinding vm schedule_ r=Some (bytes l,bytes h).
Proof.
 unfold matchesCall. destruct (comparisons p) as [|[l h] [|x xs]];try discriminate.
 destruct (advance _ _ _) as [r|] eqn:A;[|discriminate]. unfold pairValues.
 destruct (comparator _ _) as [i|];[|discriminate].
 destruct (operandData _ _) as [[a1 b1]|];[|discriminate].
 destruct (readBinding _ _ _) as [[u v]|] eqn:B;[|discriminate].
 intro E. apply andb_proj in E. destruct E as [E V].
 apply andb_proj in E. destruct E as [_ U]. apply same_yes in U,V.
 exists l,h,r;repeat split. now rewrite B,U,V.
Qed.

Definition actualSlots p port c (a:Activation ByteString):=
 match nth (steps p) (first_ c),nth (steps p) (Nat.pred (past_ c)) with
 | Some input,Some output=>
   same wire_dec (values_ input) (operandsAtCall a) &&
   same (option_dec nat_dec) (normalExit a) (Some (location_ output)) &&
   same wire_dec (values_ output)
     (if returnsDocument port then slotsAfter port (operandsAtCall a) (resultAddress a)
      else match argument (operandsAtCall a) (wireArgument port) with
           | Some result=>result::[] | None=>[] end)
 | _,_=>false end.
Definition exactActivation p c (a:Activation ByteString) :=
 exists input output,nth (steps p) (first_ c)=Some input /\ nth (steps p) (Nat.pred (past_ c))=Some output /\
   values_ input=operandsAtCall a /\ normalExit a=Some (location_ output) /\
   values_ output=object (exit_ c)::[].
Lemma exact_activation p port c a:
 locatedSlots p port c->actualSlots p port c a=true->
 exactActivation p c a /\
 (returnsDocument port=true->resultAddress a=Some (object (exit_ c))).
Proof.
 intros [x [y [L [R [_ [Z _]]]]]]. unfold actualSlots. rewrite L,R.
 intro K. destruct (andb_proj _ _ K) as [F V].
 destruct (andb_proj _ _ F) as [X Y].
 split.
 - exists x,y. exact (conj L (conj R (conj (same_yes _ _ _ X) (conj (same_yes _ _ _ Y) Z)))).
 - intros E. apply same_yes in V. rewrite Z,E in V. unfold slotsAfter in V. rewrite E in V.
   destruct (resultAddress a);congruence.
Qed.
Definition segmentsAgree abi (e:Execution ByteString) w r p :=
 let a:=project abi e in
 let '(before,writing,transport,reading,after):=slices (steps p) w r in
 tracks before (lead a) && tracks writing (body (encodeCall a)) &&
 tracks transport (between a) && tracks reading (body (decodeCall a)) &&
 tracks after (suffixSteps a) &&
 (actualSlots p (writer abi) w (encoder e) && actualSlots p (reader abi) r (decoder e)).
(* At a cut the unconsumed instruction has already been marked by the
   probe. Its document is read before executing the instruction itself.
   The register selection and the field come from independent channels. *)
Definition sampleCoordinate (f:Field ByteString):Coordinate:=(stamp f,object f).
Definition liveSlot pc_ reg (c:Cursor ByteString) (f:Field ByteString):=
 complete f && same nat_dec (observedSite f) (small pc_) &&
 same nat_dec (stamp f) (Datatypes.length (past c)) &&
 same sameCoordinate (Correspondence.measured reg (Some c)) (Some (sampleCoordinate f)) &&
 same (option_dec wire_dec) (observeAt reg (Some c)) (Some (bytes f)).
Definition liveCuts vm plan (r:Run ByteString) p :=
 match snapshots p,advance vm (sampled plan) (start r),advance vm (issued plan) (start r) with
 | input::output::[],Some i,Some w=>
   match segment vm (decodedPC plan) w with
   | Some z=>liveSlot (inputPC plan) (inputReg plan) i input &&
             liveSlot (decodedPC plan) (decodedReg plan) z output
   | None=>false end
 | _,_,_=>false end.
Definition readHere (r:Run ByteString) pc_ reg (c:Cursor ByteString) (f:Field ByteString):=
 complete f=true /\ observedSite f=small pc_ /\
 stamp f=Datatypes.length (past c) /\
 Correspondence.measured reg (Some c)=Some (stamp f,object f) /\
 Correspondence.sample (logData r) (stamp f) (object f)=Some (bytes f).
Lemma here_read r pos reg c f:
 alignedLog r c->liveSlot pos reg c f=true->readHere r pos reg c f.
Proof.
 intros L E. unfold liveSlot in E. destruct (andb_proj _ _ E) as [T V].
 destruct (andb_proj _ _ T) as [T_ M]. destruct (andb_proj _ _ T_) as [EE H].
 destruct (andb_proj _ _ EE) as [U A]. apply same_yes in A,H,M,V.
 split;[exact U|]. split;[exact A|]. split;[exact H|]. split;[exact M|].
 rewrite <-(observe_measured _ _ _ L),M in V. exact V.
Qed.
Definition independentCuts vm plan (r:Run ByteString) p :=
 exists left right i w z, snapshots p=left::right::[] /\
   advance vm (sampled plan) (start r)=Some i /\
   advance vm (issued plan) (start r)=Some w /\
   segment vm (decodedPC plan) w=Some z /\
   readHere r (inputPC plan) (inputReg plan) i left /\
   readHere r (decodedPC plan) (decodedReg plan) z right /\
   source vm plan ByteString r=Some (bytes left) /\
   decode vm plan ByteString (Some w)=Some (bytes right).
Lemma exact_cuts vm plan (r:Run ByteString) p:
 liveCuts vm plan r p=true->independentCuts vm plan r p.
Proof.
 unfold liveCuts,independentCuts.
 destruct (snapshots p) as [|l [|h [|v t]]];try discriminate.
 destruct (advance vm (sampled plan) _) as [i|] eqn:I;[|discriminate].
 destruct (advance vm (issued plan) _) as [w|] eqn:W;[|discriminate].
 destruct (segment vm (decodedPC plan) _) as [z|] eqn:Z;[|discriminate].
 intro K. destruct (andb_proj _ _ K) as [L H].
 exists l,h,i,w,z. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[exact Z|].
 split;[exact (here_read _ _ _ _ _ (alignedAll _ _ _ _ _ (originAligned r) I) L)|].
 split;[exact (here_read _ _ _ _ _ (segmentAligned _ _ _ _ _
       (alignedAll _ _ _ _ _ (originAligned r) W) Z) H)|].
 unfold source,decode. rewrite I,Z. split.
 - exact (same_yes _ _ _ (proj2 (andb_proj _ _ L))).
 - exact (same_yes _ _ _ (proj2 (andb_proj _ _ H))).
Qed.
Definition partsAgree abi config e w r p :=
 liveCuts (measuredImage config) (measuredPlan config) (receiptOf (project abi e)) p &&
 segmentsAgree abi e w r p &&
 matchesCall (measuredImage config) (measuredPlan config) (receiptOf (project abi e)) p.
Lemma aligned_activations abi config e w r p:
 pair p abi config=Some (w,r)->partsAgree abi config e w r p=true->
 exactActivation p w (encoder e) /\ exactActivation p r (decoder e) /\
 (returnsDocument (reader abi)=true->resultAddress (decoder e)=Some (object (exit_ r))).
Proof.
 intros PC K. destruct (pair_bindings _ _ _ _ _ PC) as [W R].
 destruct (andb_proj _ _ (proj1 (andb_proj _ _ K))) as [_ S]. unfold segmentsAgree in S.
 destruct (slices _ _ _) as [[[[a b] c] d] rest].
 destruct (andb_proj _ _ S) as [_ M]. destruct (andb_proj _ _ M) as [L H].
 exact (conj (proj1 (exact_activation _ _ _ _ W L)) (exact_activation _ _ _ _ R H)).
Qed.
Lemma map_append {A B:Type} (f:A->B) (xs ys:list A):
 map f (xs++ys)=map f xs++map f ys.
Proof. induction xs;cbn [app map];congruence. Qed.
Theorem aligned_sequence abi config e w r p:
 partsAgree abi config e w r p=true->
 map stampOf (steps p)=map signature (chronology (project abi e)).
Proof.
 intros C. destruct (andb_proj _ _ (proj1 (andb_proj _ _ C))) as [_ S].
 unfold segmentsAgree in S. pose proof (partition (steps p) w r) as R.
 destruct (slices _ _ _) as [[[[a b] c] d] rest].
 repeat match goal with
 | H:andb _ _=true |- _=>apply andb_proj in H;destruct H end.
 repeat match goal with
 | H:tracks _ _=true |- _=>apply tracks_exact in H end.
 unfold chronology. rewrite <-R. repeat rewrite map_append. congruence.
Qed.
Definition selectMonitor abi sites (e:Execution ByteString) p :=
 match pair p abi sites with
 | Some (w,r)=>if partsAgree abi sites e w r p then Some (fields w r) else None
 | None=>None end.
(* Only the independent channel is installed here. The program, pre-state,
   argument vectors, Qt heap updates and replay data are left untouched. *)
Definition attach abi sites (e:Execution ByteString) p :=
 execution ByteString (receiver e) (globalsAtEntry e) (initialWorld e)
 (encoder e) (decoder e) (setup e) (transport e) (teardown e)
 (selectMonitor abi sites e p).
Theorem independent abi sites e p:
 initialObject abi (attach abi sites e p)=initialObject abi e /\
 finalObject abi (attach abi sites e p)=finalObject abi e /\
 receiptOf (project abi (attach abi sites e p))=receiptOf (project abi e).
Proof. repeat split. Qed.

Definition outputSample abi sites e p :=
 unpack (outputField (evidence (attach abi sites e p))).
Definition measuredDifference abi sites p d :=
 match pair p abi sites with
 | None=>True
 | Some (w,r)=>unpack (Some (exit_ r))<>Some d
 end.
Lemma separation abi sites p d e:
 measuredDifference abi sites p d->outputSample abi sites e p<>Some d.
Proof.
 unfold measuredDifference,outputSample,evidence,attach. cbn [monitor].
 unfold selectMonitor. destruct (pair p abi sites) as [[w r]|];[|discriminate].
 destruct (partsAgree abi sites e w r p);[exact (fun H=>H)|discriminate].
Qed.
Definition extendLeft {A} dec {x y:A} (r:ProofOf (x=y)) z
 (N:y<>x):{k:nat|failed (frontier (extend dec r z)) k}.
Proof.
 destruct (explain r (fun E=>N (eq_sym E))) as [i H]. exists i.
 destruct H as [Q [M B]]. exists Q. split;[apply union;now left|assumption].
Defined.
Section Report.
Variable program_:Program.
Variable plan:Schedule.
Variable layout:Ports.
Variable sites_:Sites.
Variable ids:list nat.
Variable fixed:fixedSource program_ plan layout ByteString wire_dec ids.

Definition membership d e p k :=
 member k ids /\ ~caseAt program_ plan layout ByteString wire_dec k d
   (attach layout sites_ e p).

(* All completions of an incomplete observation are quantified. A missing
   response cannot be replaced by a convenient successful answer. *)
Definition output_failure d p e (N:outputSample layout sites_ e p<>Some d):
 {k:nat|membership d e p k}.
Proof.
 pose (a:=project layout (attach layout sites_ e p)).
 pose proof N as H.
 assert (F:{k:nat|failed (frontier (sourceProof program_ plan layout ByteString wire_dec d a)) k}).
 { unfold sourceProof,requireEvidence. apply witnessThrough,witnessThrough.
   apply extendLeft. exact H. }
 destruct F as [k V]. exists k. split;[rewrite <-(fixed d a);now apply found|].
 destruct V as [Q [M B]]. intro C;exact (B (C Q M)).
Defined.

Definition difference d p (N:measuredDifference layout sites_ p d)
 (e:Execution ByteString):{k:nat|membership d e p k}:=
 output_failure d p e (separation _ _ _ _ e N).
Definition missing d p e (N:selectMonitor layout sites_ e p=None):
 {k:nat|membership d e p k}.
Proof.
 apply output_failure. unfold outputSample,evidence,attach.
 cbn [monitor]. rewrite N. discriminate.
Defined.
Theorem registered d p e:
 (forall k,member k ids->caseAt program_ plan layout ByteString wire_dec k d
    (attach layout sites_ e p))->
 exists w r, pair p layout sites_=Some (w,r) /\
             partsAgree layout sites_ e w r p=true /\
             unpack (Some (exit_ r))=Some d.
Proof.
 intro H.
 destruct (selectMonitor layout sites_ e p) eqn:K.
 - unfold selectMonitor in K.
   destruct (pair p layout sites_) as [[w r]|] eqn:J;[|discriminate].
   destruct (partsAgree layout sites_ e w r p) eqn:A;[|discriminate].
   exists w,r. split;[reflexivity|]. split;[exact A|].
   destruct (option_dec wire_dec (unpack (Some (exit_ r))) (Some d)) as [E|N];
     [assumption|].
   assert (D:measuredDifference layout sites_ p d) by
     (unfold measuredDifference;rewrite J;assumption).
   destruct (difference d p D e) as [k [M F]]. exact (False_rect _ (F (H k M))).
 - destruct (missing d p e K) as [k [M F]]. exact (False_rect _ (F (H k M))).
Qed.
End Report.

(* Exact binary payload emitted after the GDCA header and build identity.
   Decode outside the kernel only as a proposal. Import accepts a packet
   after the kernel has reconstructed every byte of the input. *)
Definition digit (x:Z):=Z.land x (unsigned 255%uint63).
Fixpoint little n (x:Z) : ByteString :=
 match n with O=>[]|S k=>digit x::little k (Z.shiftr x (unsigned 8%uint63)) end.
Definition u64:=little 8.
Definition sizeWord (n:nat):=u64 (Z.of_nat n).
Definition boolWord b:=u64 (if b:bool then one else Z0).
Definition dataBytes (f:Field ByteString):=
 sizeWord (stamp f)++sizeWord (observedSite f)++u64 (object f)++
 boolWord (complete f)++sizeWord (Datatypes.length (bytes f))++bytes f.
Definition callBytes c:=
 sizeWord (function_ c)++sizeWord (first_ c)++sizeWord (past_ c)++
 boolWord (returned_ c)++dataBytes (entry_ c)++dataBytes (exit_ c).

Fixpoint flat_map {A B} (f:A->list B) xs:=
 match xs with []=>[] | a::t=>f a++flat_map f t end.
Definition sampleBytes i:=sizeWord (location_ i)++sizeWord (width_ i)++u64 (word_ i)++
 sizeWord (Datatypes.length (values_ i))++flat_map u64 (values_ i).
Definition payloadBytes cap :=
 boolWord (lost cap)++sizeWord (Datatypes.length (calls cap))++flat_map callBytes (calls cap)++
 sizeWord (Datatypes.length (comparisons cap))++
 flat_map (fun pair=>dataBytes (fst pair)++dataBytes (snd pair)) (comparisons cap)++
 sizeWord (Datatypes.length (snapshots cap))++flat_map dataBytes (snapshots cap)++
 sizeWord (Datatypes.length (steps cap))++flat_map sampleBytes (steps cap).

(* Bind a proposal to its independent original bytes at the same root.
   The failed transfer is explicitly lost. Keep the original events so
   the mismatch cannot silently change the chronological evidence. *)
Record Recording:=recordingOf { originalBytes:ByteString; proposed:Packet }.
Definition intact r:=same wire_dec (payloadBytes (proposed r)) (originalBytes r).
Definition received r:=
 let p:=proposed r in
 if intact r then p else packet true (calls p) (comparisons p) (snapshots p) (steps p).
Lemma accepted_wire r:intact r=true->
 received r=proposed r /\ payloadBytes (received r)=originalBytes r.
Proof.
 intro H. unfold received. rewrite H. split;[reflexivity|].
 exact (same_yes _ _ _ H).
Qed.
Lemma rejected_wire r abi config:intact r=false->
 payloadBytes (proposed r)<>originalBytes r /\ lost (received r)=true /\
 pair (received r) abi config=None.
Proof.
 intro H. split.
 - unfold intact,same in H. destruct (wire_dec _ _);[discriminate|assumption].
 - assert (A:lost (received r)=true) by (unfold received;rewrite H;reflexivity).
   split;[exact A|]. unfold pair,ordered. rewrite A.
   destruct (uniqueCall (received r) (encodeSite config)), (uniqueCall (received r) (decodeSite config));reflexivity.
Qed.

(* Convenient bit-exact constants for proof files. The frontend writes
   at most two machine words per byte; no UTF-8 normalization is applied. *)
Local Open Scope uint63_scope.
Fixpoint blobAt s at_ (n:nat):ByteString :=
 match n with
 | O=>[]
 | S k=>let read:=fun off=>I.sub (SText.get s off) 65 in
   unsigned (I.add (I.lsl (read at_) 4) (read (I.add at_ 1)))::
   blobAt s (I.add at_ 2) k end.
Definition blob s:=blobAt s 0 (small (I.div (SText.length s) 2)).
Definition word64 lo hi:=integer64 lo hi.
Local Close Scope uint63_scope.
Print Assumptions registered.
Print Assumptions difference.
Print Assumptions independent.

Section Endpoint.
Variable vm:Program.
Variable schedule_:Schedule.
Variable abi_:Ports.
Variable entrySites:Sites.
Variable inventory:list nat.
Variable stable_:fixedSource vm schedule_ abi_ ByteString wire_dec inventory.

(* Failure of a recorded wire guard yields an actual negative member
   even when the two observed documents compare equal. *)
Definition wireViolation d p e
 (bad:bindValue wire_dec
   (unpack (wireOut (evidence (attach abi_ entrySites e p))))
   (unpack (wireIn (evidence (attach abi_ entrySites e p))))=false):
 {k:nat | membership vm schedule_ abi_ entrySites inventory d e p k}.
Proof.
 pose (a:=project abi_ (attach abi_ entrySites e p)).
 assert (W:{i:nat|failed (frontier (sourceProof vm schedule_ abi_ ByteString wire_dec d a)) i}).
 { unfold sourceProof,requireEvidence. apply witnessThrough.
   cbn [gateList]. apply witnessGuard,witnessGuard.
   change (bindValue wire_dec (unpack (wireOut (observed a))) (unpack (wireIn (observed a)))=false) in bad.
   rewrite bad. match goal with |- {i:nat|failed (frontier (guard ?j false _)) i}=>exists j end.
   exists (false=true). split;[now left|discriminate]. }
 destruct W as [k H]. exists k. split;[rewrite <-(stable_ d a);now apply found|].
 destruct H as [P [A N]]. intro R;exact (N (R _ A)).
Defined.

Definition condition (p:Packet) d:Prop:=
 match pair p abi_ entrySites with
 | None=>True
 | Some (w,r)=>bytes (entry_ w)=d /\
   (bindValue wire_dec (unpack (Some (exit_ w))) (unpack (Some (entry_ r)))=false \/
    unpack (Some (exit_ r))<>Some d)
 end.
Definition violation (p:Packet) d (negative:condition p d) (e:Execution ByteString):
 {k:nat | membership vm schedule_ abi_ entrySites inventory d e p k}.
Proof.
 destruct (selectMonitor abi_ entrySites e p) as [o|] eqn:obs.
 - unfold selectMonitor in obs. unfold condition in negative.
   destruct (pair p abi_ entrySites) as [[w r]|] eqn:R;[|discriminate].
   destruct (partsAgree abi_ entrySites e w r p);[|discriminate].
   destruct (bindValue wire_dec (unpack (Some (exit_ w))) (unpack (Some (entry_ r)))) eqn:W.
   + apply (difference _ _ _ _ _ stable_). unfold measuredDifference.
     rewrite R. destruct negative as [_ [E|E]];[discriminate|assumption].
   + apply (wireViolation d p e).
     unfold evidence,attach;cbn [monitor].
     unfold selectMonitor. rewrite R. destruct (partsAgree abi_ entrySites e w r p);
       [exact W|reflexivity].
 - exact (missing _ _ _ _ _ stable_ _ _ _ obs).
Defined.
End Endpoint.
Print Assumptions violation.
