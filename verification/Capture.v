(* The in-memory observer channel. This is an untrusted *second*
   measurement. A packet does not provide machine registers, heap effects,
   the reference document or a boolean comparison result. *)
Require Export Boundary.
Local Open Scope bool_scope.
Definition ByteString:=list Z.
Record Sample:=sample {location_:nat; width_:nat; word_:Z}.
Record Call:=call {
 function_:nat; first_:nat; past_:nat; returned_:bool;
 entry_:Field ByteString; exit_:Field ByteString
}.
Record Packet:=packet {lost:bool; calls:list Call; steps:list Sample}.
Record Sites:=sites {encodeSite:nat; decodeSite:nat}.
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
Definition ordered p abi w r :=
 negb (lost p) && interval (steps p) (writer abi) w &&
 interval (steps p) (reader abi) r && Nat.ltb (past_ w) (first_ r).
Definition pair p abi sites :=
 match uniqueCall p (encodeSite sites),uniqueCall p (decodeSite sites) with
 | Some w,Some r=>if ordered p abi w r then Some (w,r) else None
 | _,_=>None end.
Theorem pair_exact p abi sites w r:
 pair p abi sites=Some (w,r) <->
 candidates (steps p) (encodeSite sites) (calls p)=w::[] /\
 candidates (steps p) (decodeSite sites) (calls p)=r::[] /\ ordered p abi w r=true.
Proof.
 unfold pair. split.
 - destruct (uniqueCall p (encodeSite sites)) as [u|] eqn:A;try discriminate.
   destruct (uniqueCall p (decodeSite sites)) as [v|] eqn:B;try discriminate.
   destruct (ordered p abi u v) eqn:C;try discriminate. intro E. inversion E;subst.
   split;[now apply unique_exact|]. split;[now apply unique_exact|assumption].
 - intros [A [B C]]. apply unique_exact in A,B. now rewrite A,B,C.
Qed.
Definition fields w r:=observations ByteString
  (Some (entry_ w)) (Some (exit_ r)) (Some (exit_ w)) (Some (entry_ r)) false.

Definition controlOf i:=match width_ i with O=>None|S _=>Some (width_ i,word_ i) end.
Definition stampOf (i:Sample):=(location_ i,controlOf i).
Definition signature {D} (x:Step D):=(location x,control x).
Definition mark_dec (a b:nat*option (nat*Z)):{a=b}+{a<>b}.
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

Definition partsAgree abi (e:Execution ByteString) w r p :=
 let a:=project abi e in
 let '(before,writing,transport,reading,after):=slices (steps p) w r in
 tracks before (lead a) && tracks writing (body (encodeCall a)) &&
 tracks transport (between a) && tracks reading (body (decodeCall a)) &&
 tracks after (suffixSteps a).
Definition selectMonitor abi sites (e:Execution ByteString) p :=
 match pair p abi sites with
 | Some (w,r)=>if partsAgree abi e w r p then Some (fields w r) else None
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
 destruct (partsAgree abi e w r p);[exact (fun H=>H)|discriminate].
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
             partsAgree layout e w r p=true /\
             unpack (Some (exit_ r))=Some d.
Proof.
 intro H.
 destruct (selectMonitor layout sites_ e p) eqn:K.
 - unfold selectMonitor in K.
   destruct (pair p layout sites_) as [[w r]|] eqn:J;[|discriminate].
   destruct (partsAgree layout e w r p) eqn:A;[|discriminate].
   exists w,r. split;[reflexivity|]. split;[exact A|].
   destruct (option_dec wire_dec (unpack (Some (exit_ r))) (Some d)) as [E|N];
     [assumption|].
   assert (D:measuredDifference layout sites_ p d) by
     (unfold measuredDifference;rewrite J;assumption).
   destruct (difference d p D e) as [k [M F]]. exact (False_rect _ (F (H k M))).
 - destruct (missing d p e K) as [k [M F]]. exact (False_rect _ (F (H k M))).
Qed.
End Report.

(* Exact binary payload emitted after the GDC1 header and build identity.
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
Definition sampleBytes i:=sizeWord (location_ i)++sizeWord (width_ i)++u64 (word_ i).
Fixpoint flat_map {A B} (f:A->list B) xs:=
 match xs with []=>[] | a::t=>f a++flat_map f t end.
Definition payloadBytes cap :=
 boolWord (lost cap)++sizeWord (Datatypes.length (calls cap))++flat_map callBytes (calls cap)++
 sizeWord (Datatypes.length (steps cap))++flat_map sampleBytes (steps cap).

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
   destruct (partsAgree abi_ e w r p);[|discriminate].
   destruct (bindValue wire_dec (unpack (Some (exit_ w))) (unpack (Some (entry_ r)))) eqn:W.
   + apply (difference _ _ _ _ _ stable_). unfold measuredDifference.
     rewrite R. destruct negative as [_ [E|E]];[discriminate|assumption].
   + apply (wireViolation d p e).
     unfold evidence,attach;cbn [monitor].
     unfold selectMonitor. rewrite R. destruct (partsAgree abi_ e w r p);
       [exact W|reflexivity].
 - exact (missing _ _ _ _ _ stable_ _ _ _ obs).
Defined.
End Endpoint.
Print Assumptions violation.
