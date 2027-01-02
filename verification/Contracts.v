(* Library contracts include Qt and the linked C and C++ interfaces.
   Its only choices are ordinary results and exceptions at the captured ABI.
   The caller must establish the argument obligations and progress. *)
Require Export Semantics.
Local Open Scope uint63_scope.

Definition liveRange h address size :=
 match locate (regions h) address (unsigned size) with Some _=>true|None=>false end.
Definition compatible h d v :=
 andb (orb (negb (flag (kind d) 2)) (defined v))
 (if orb (flag (kind d) 1) (orb (I.ltb 0 (bits d)) (I.ltb 1 (lo d)))
  then andb (defined v)
       (andb (orb (negb (flag (kind d) 1)) (nonzero (raw v)))
        (andb (aligned (raw v) (lo d))
            (orb (I.eqb (bits d) 0) (liveRange h (raw v) (bits d)))))
  else true).
Fixpoint argumentsValid s xs:bool:=
 match xs with
 | []=>true
 | d::a::tail=>match operand (symbols s) (regs (active s)) a with
    | Some v=>andb (compatible (ram s) d v) (argumentsValid s tail)
    | None=>false end
 | _=>false end.
Fixpoint postArgs s h result xs:Prop:=
 match xs with
 | []=>True
 | d::a::tail=>match operand (symbols s) (regs (active s)) a with
   | Some v=>(flag (kind d) 8=true->result=v) /\
             (flag (kind d) 4=true->compatible h d v=true) /\ postArgs s h result tail
   | None=>False end
 | _=>False end.
(* Preserve caller stack allocations, including lifetime and provenance.
   Read-only functions preserve all bytes. Otherwise the ABI may allow
   writes through aliases, including writes to caller-owned data. *)
Fixpoint stackShape rs :=
 match rs with
 | []=>[]
 | r::tail=>match owner r with
   | O=>stackShape tail
   | S k=>(k,base r,extent r,alive r,provenance r)::stackShape tail end end.
Definition effects s d h :=
 stackShape (regions h)=stackShape (regions (ram s)) /\
 (flag (hi d) 4=true -> h=ram s).
Definition normalResult s op v h :=
 let f:=assign (active s) (dst op) v in
 let f':=if I.eqb (z op) 0 then f else enter f (block op) (y op) None in
 continueAt s f' (y op) h.
Definition thrownResult s op e h :=
 if I.eqb (z op) 0 then propagate e (symbols s) h (stack s) else
 let target:=I.sub (z op) 1 in
 continueAt s (enter (active s) (block op) target (Some e)) target h.
Definition resultFits op v :=
 if I.eqb (width op) 0 then v=number Z0 else
 fits (width op) (raw v)=true /\ fits (width op) (missing v)=true.
(* Extra bits in the result descriptor come from the linked symbol's
   typed library signature. 0 means an ordinary external call.
   C malloc, calloc and free use codes 1,2,3. C++ has a high tag bit,
   then array, explicit alignment, nothrow, size and deallocation bits. *)
Module StorageABI.
Fixpoint read (s:State) args:option (list Z):=
 match args with
 | []=>Some []
 | _::a::t=>match scalar (symbols s) (regs (active s)) a,read s t with
   | Some v,Some tail=>Some (v::tail)
   | _,_=>None end
 | _=>None end.
Fixpoint baseAt (rs:list Region) addr:=
 match rs with
 | []=>None
 | r::t=>if andb (alive r) (Z.eqb addr (base r)) then Some r else baseAt t addr end.
Fixpoint vacant rs ptr past_:=
 match rs with
 | []=>true
 | r::t=>andb
   (orb (negb (alive r))
      (orb (Z.leb past_ (base r)) (Z.leb (Z.add (base r) (Z.max one (extent r))) ptr)))
   (vacant t ptr past_) end.
Definition family r kind_:=
 if storageDec (provenance r) kind_ then Nat.eqb (owner r) O else false.
Definition freeOK before after ptr kind_ size:=
 if Z.eqb ptr Z0 then true else
 match baseAt (regions before) ptr,baseAt (regions after) ptr with
 | Some r,None=>andb (family r kind_)
    (match size with Some n=>Z.eqb (extent r) n|None=>true end)
 | _,_=>false end.
Definition powerOfTwo z:=
 andb (Z.ltb Z0 z) (Z.eqb (Z.land z (Z.sub z one)) Z0).
Definition createOK before after ptr kind_ n align_:=
 let end_:=Z.add ptr (Z.max one n) in
 match baseAt (regions after) ptr with
 | None=>false
 | Some r=>andb (andb (Z.ltb Z0 ptr) (fits 64 end_))
    (andb (andb (powerOfTwo align_) (Z.eqb (Z.modulo ptr align_) Z0))
      (andb (vacant (regions before) ptr end_)
        (andb (family r kind_) (Z.eqb (extent r) n)))) end.
Definition permitted s (i:Instruction) d args (throws:bool) result after:=
 let tag:=I.land (I.lsr (hi d) 3) 255 in
 let before:=ram s in let ptr:=raw result in
 if I.eqb tag 0 then true else
 let align_:=unsigned (I.lsr (hi d) 16) in
 match read s args with
 | None=>false
 | Some fields=>
 if flag tag 32 then
    let array:=flag tag 1 in
    if flag tag 16 then
      match fields with
      | []=>false
      | a::rest=>
        let sized:=flag tag 8 in
        let suffix:=if sized then match rest with _::t=>t|_=>[] end else rest in
        let size:=if sized then match rest with n::_=>Some n|_=>None end else None in
        let explicit:=if flag tag 2 then match suffix with k::_=>k|_=>Z0 end else Z0 in
        andb (negb throws) (andb (if flag tag 2 then powerOfTwo explicit else true)
          (andb (if sized then match size with Some _=>true|_=>false end else true)
             (freeOK before after a (NewStorage array explicit) size))) end
    else
      match fields with
      | []=>false
      | n::rest=>
         let explicit:=if flag tag 2 then match rest with a::_=>a|_=>Z0 end else Z0 in
         let a:=if flag tag 2 then explicit else align_ in
         andb (powerOfTwo a)
           (if throws then negb (flag tag 4)
            else andb (defined result)
               (if Z.eqb ptr Z0 then flag tag 4
                else createOK before after ptr (NewStorage array explicit) n a)) end
 else if throws then false else
 match fields with
 | a::[]=>if I.eqb tag 3 then freeOK before after a CStorage None else
      andb (andb (I.eqb tag 1) (defined result))
        (orb (Z.eqb ptr Z0) (createOK before after ptr CStorage a align_))
 | a::b::[]=>let n:=Z.mul a b in andb (andb (I.eqb tag 2) (defined result))
      (orb (Z.eqb ptr Z0) (andb (fits 64 n) (createOK before after ptr CStorage n align_)))
 | _=>false end
 end.
End StorageABI.
Inductive abiEffect (s:State) (op:Instruction) (d:Arg) (xs:list Arg):Result->Prop:=
 | abiReturns v h:StorageABI.permitted s op d xs false v h=true->flag (hi d) 2=false->effects s d h->resultFits op v->
   compatible h d v=true->postArgs s h v xs->abiEffect s op d xs (normalResult s op v h)
 | abiThrows e h:StorageABI.permitted s op d xs true e h=true->flag (hi d) 1=false->effects s d h->defined e=true->
   fits 128 (raw e)=true->abiEffect s op d xs (thrownResult s op e h).
(* Independent sign/magnitude rule for all scalar binary64 predicates.
   In particular, an unordered operand never compares equal to itself. *)
Inductive FP64:=Nan64|Minus64 (m:positive)|Zero64|Plus64 (m:positive).
Definition unpack64 word:=
 let magnitude:=magnitude64 word in
 if Z.ltb infinity64 magnitude then Nan64 else
 match magnitude with
 | Z0=>Zero64
 | Zpos x=>if sign64 word then Minus64 x else Plus64 x
 | Zneg x=>if sign64 word then Plus64 x else Minus64 x end.
Definition order64 a b:=
 match a,b with
 | Nan64,_ | _,Nan64=>None
 | Minus64 x,Minus64 y=>Some (CompOpp (PosDef.Pos.compare x y))
 | Plus64 x,Plus64 y=>Some (PosDef.Pos.compare x y)
 | Zero64,Zero64=>Some Eq
 | Minus64 _,_ | _,Plus64 _=>Some Lt
 | _,_=>Some Gt end.
Definition predicate64 tag a b:=
 match order64 (unpack64 a) (unpack64 b) with
 | None=>flag tag 8
 | Some Eq=>flag tag 1
 | Some Gt=>flag tag 2
 | Some Lt=>flag tag 4 end.
Definition numericKey n:=match n with
 | Nan64=>None | Zero64=>Some Z0 | Minus64 m=>Some (Zneg m) | Plus64 m=>Some (Zpos m) end.
Lemma orderedKey word:numericKey (unpack64 word)=rank64 word.
Proof.
 unfold unpack64,rank64. destruct (Z.ltb _ _);[reflexivity|].
 destruct (magnitude64 word), (sign64 word);reflexivity.
Qed.
Theorem predicate_refinement mask a b:cmp64 mask a b=predicate64 mask a b.
Proof.
 unfold cmp64,rankOrder,predicate64. rewrite <-!orderedKey.
 destruct (unpack64 a), (unpack64 b);try reflexivity;
  cbn [numericKey order64 Z.compare];
  repeat match goal with |-context [match ?k with Eq=>_ | Lt=>_ | Gt=>_ end]=>destruct k end;
  reflexivity.
Qed.

Lemma compare_semantics s i:opcode i=Op_fcmp->forall p,
 dispatch p s i=compareStep predicate64 s i.
Proof.
 intros E p. unfold dispatch. cbv zeta. rewrite E. unfold compareStep. cbv zeta.
 destruct (args i) as [|a [|b [|k t]]];try reflexivity.
 destruct (andb _ _);[|reflexivity].
 destruct (scalar (symbols s) (regs (active s)) a), (scalar (symbols s) (regs (active s)) b);try reflexivity. now rewrite predicate_refinement.
Qed.
(* Relate the value installed in the destination register to the
   operand's relocation in this invocation. Memory and stack are intact. *)
Definition localTransfer s i r:Prop:=
 match threadAddress s i with
 | None=>r=Unresolved
 | Some a=>r=Next (state (I.add (pc s) 1) (assign (active s) (dst i) (number a))
                          (stack s) (ram s) (symbols s))
 end.
Theorem local_exact p s i r:opcode i=Op_tls->(dispatch p s i=r <->localTransfer s i r).
Proof.
 intro H. unfold dispatch,localTransfer. cbv zeta. rewrite H.
 destruct (threadAddress s i);split;intro E;symmetry;exact E.
Qed.
Definition computedNumber s i r:Prop:=
 match Binary64.compute s i with
 | None=>r=Unresolved
 | Some a=>r=Next (state (I.add (pc s) 1) (assign (active s) (dst i) (number a))
                          (stack s) (ram s) (symbols s)) /\
   exists n,Binary64.evaluate s i=Some n /\ Binary64.decode a=n /\
     fits 64 a=true /\ SpecFloat.valid_binary Binary64.precision Binary64.maximum n=true /\
     n<>SpecFloat.S754_nan /\
     (forall u v w,Binary64.ternary s i=Some (u,v,w)->
       n=Binary64.separate u v w /\ n=Binary64.contracted u v w) /\
     (forall u,Binary64.roundedInput s i=Some u->Binary64.roundOK (x i) u n=true)
 end.
Theorem number_exact p s i r:opcode i=Op_fmath->(dispatch p s i=r <->computedNumber s i r).
Proof.
 intro H. unfold dispatch,computedNumber. cbv zeta. rewrite H.
 unfold Binary64.compute. destruct (Binary64.evaluate s i) as [n|] eqn:Eval;[|split;auto].
 destruct (Binary64.encode n) as [word|] eqn:K;[|split;auto].
 split.
 - intro E. split;[symmetry;exact E|]. exists n.
   destruct (Binary64.exact_word _ _ K) as [F [V [A N]]].
   refine (conj eq_refl (conj A (conj F (conj V (conj N _))))).
   unfold Binary64.evaluate in Eval.
   destruct (I.eqb (width i) 64);[|discriminate].
   split.
   + intros u v w E3. rewrite E3 in Eval. exact (Binary64.contraction _ _ _ _ Eval).
   + intros u U. unfold Binary64.ternary,Binary64.roundedInput in Eval. unfold Binary64.roundedInput in U.
     destruct (args i) as [|a [|b tail]] eqn:G;try discriminate.
     rewrite U in Eval. exact (Binary64.checked_interval _ _ _ Eval).
 - intros [E _]. exact (eq_sym E).
Qed.
Definition integerResult s i r:Prop:=
 match Binary64.toInt s i with
 | None=>r=Unresolved
 | Some a=>r=Next (state (I.add (pc s) 1) (assign (active s) (dst i) (number a))
                          (stack s) (ram s) (symbols s)) /\
   exists n,Binary64.integral s i=Some n /\ Z.eqb (Binary64.recoverInt i a) n=true
 end.
Theorem integer_exact p s i r:opcode i=Op_fpint->(dispatch p s i=r <->integerResult s i r).
Proof.
 intro H. unfold dispatch,integerResult. cbv zeta. rewrite H.
 unfold Binary64.toInt. destruct (Binary64.integral s i) as [n|];[|split;auto].
 destruct (Z.eqb _ _) eqn:V;[|split;auto]. split.
 - intro E. split;[symmetry;exact E|]. now exists n.
 - intros [E _]. exact (eq_sym E).
Qed.
Inductive Filled gs rs total : Id->list Arg->Value->Value->Prop :=
 | fillEnd pos v:I.eqb pos total=true->Filled gs rs total pos [] v v
 | fillOne pos m a t acc v result:
   fieldFits pos total m a=true->operand gs rs a=Some v->
   Filled gs rs total (I.add pos (bits a)) t (putField acc v pos (bits a)) result->
   Filled gs rs total pos (m::a::t) acc result.
Lemma collect_sound gs rs total:forall fields pos acc v,
 collectFields gs rs total pos fields acc=Some v->Filled gs rs total pos fields acc v.
Proof.
 fix IH 1. intros [|m [|a t]] pos acc v;cbn [collectFields];try discriminate.
 - destruct (I.eqb pos total) eqn:E;[|discriminate]. injection 1 as <-. now constructor.
 - destruct (fieldFits _ _ _ _) eqn:P;[|discriminate].
   destruct (operand _ _ _) eqn:A;[|discriminate].
   intro K. eapply fillOne;[exact P|exact A|]. now apply IH.
Qed.
Definition recordEffect s i r:Prop:=
 match recordStore s i with
 | None=>r=Unresolved
 | Some h=>r=continueAt s (active s) (I.add (pc s) 1) h /\
   exists a fields ptr v,args i=a::fields /\
     scalar (symbols s) (regs (active s)) a=Some ptr /\
     Filled (symbols s) (regs (active s)) (y i) 0 fields (number Z0) v /\
     store (ram s) ptr (y i) (x i) v=Some h
 end.
Theorem record_exact p s i r:opcode i=Op_record->(dispatch p s i=r <->recordEffect s i r).
Proof.
 intro H. unfold dispatch,recordEffect. cbv zeta. rewrite H.
 destruct (recordStore s i) as [h|] eqn:M;[|split;auto].
 split;[intro E;split;[symmetry;exact E|]|intros [E _];exact (eq_sym E)].
 unfold recordStore in M. destruct (args i) as [|a t];[discriminate|].
 cbv zeta in M. destruct (scalar _ _ _) as [ptr|] eqn:A;[|discriminate].
 destruct (collectFields _ _ _ _ _ _) as [v|] eqn:V;[|discriminate].
 exists a,t,ptr,v. split;[reflexivity|]. split;[exact A|].
 split;[now apply collect_sound|exact M].
Qed.

Definition catchEffect s i r:Prop:=
 match catchWord s with
 | None=>r=Unresolved
 | Some a=>r=continueAt s (assign (active s) (dst i) a) (I.add (pc s) 1) (ram s) /\
   exists v,exception (active s)=Some v /\ slice a 0 64=slice v 0 64 /\ defined (slice a 64 32)=false end.
Theorem catch_exact p s i r:opcode i=Op_catch->(dispatch p s i=r <->catchEffect s i r).
Proof.
 intro H. unfold dispatch,catchEffect. cbv zeta. rewrite H.
 unfold catchWord. destruct (exception _) as [v|];[|split;auto].
 destruct (sameValue _ _) as [E|];[|split;auto].
 destruct (defined _) eqn:D;[split;auto|].
 split;[intro A;split;[symmetry;exact A|now exists v]|intros [A _];exact (eq_sym A)].
Qed.
Definition narrowResult s i r:Prop:=
 match Narrow.compute s i with
 | None=>r=Unresolved
 | Some a=>r=Next (state (I.add (pc s) 1) (assign (active s) (dst i) (number a))
                          (stack s) (ram s) (symbols s)) /\
   exists n,Narrow.evaluate s i=Some n /\ Narrow.decode a=n /\
     fits 32 a=true /\ SpecFloat.valid_binary Narrow.precision Narrow.maximum n=true /\
     n<>SpecFloat.S754_nan end.
Theorem narrow_exact p s i r:opcode i=Op_narrow->(dispatch p s i=r <->narrowResult s i r).
Proof.
 intro H. unfold dispatch,narrowResult. cbv zeta. rewrite H.
 unfold Narrow.compute. destruct (Narrow.evaluate s i) as [n|];[|split;auto].
 destruct (Narrow.encode n) as [word|] eqn:K;[|split;auto].
 split.
 - intro E. split;[symmetry;exact E|]. exists n.
   destruct (Narrow.packed _ _ K) as [F [V [A N]]].
   exact (conj eq_refl (conj A (conj F (conj V N)))).
 - intros [E _]. exact (eq_sym E).
Qed.
Definition outcomes p s op r:Prop:=
 match opcode op with
 | Op_qt | Op_library=>match args op with
   | d::xs=>if argumentsValid s xs then abiEffect s op d xs r else r=Unresolved
   | []=>r=Unresolved end
 | Op_narrow=>narrowResult s op r
 | Op_catch=>catchEffect s op r
 | Op_record=>recordEffect s op r
 | Op_fpint=>integerResult s op r
 | Op_fmath=>computedNumber s op r
 | Op_tls=>localTransfer s op r
 | Op_fcmp=>compareStep predicate64 s op=r
 | _=>dispatch p s op=r end.
Definition transition p s:Result->Prop:=
 match fetch p (pc s) with
 | Some op=>outcomes p s op
 | None=>fun r=>Unresolved=r end.

Section Evaluation.
Variable p:Program.
Inductive evaluates :State->bool->Prop:=
 | returned s b:transition p s (Finish b) -> evaluates s b
 | advanced s t b:transition p s (Next t) -> evaluates t b ->evaluates s b.
End Evaluation.
