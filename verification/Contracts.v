(* Qt is a trusted interface, not a source of arbitrary instruction effects.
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
   | S k=>(k,base r,extent r,alive r,fromMalloc r)::stackShape tail end end.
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
Inductive qtEffect (s:State) (op:Instruction) (d:Arg) (xs:list Arg):Result->Prop:=
 | qtReturns v h:flag (hi d) 2=false->effects s d h->resultFits op v->
   compatible h d v=true->postArgs s h v xs->qtEffect s op d xs (normalResult s op v h)
 | qtThrows e h:flag (hi d) 1=false->effects s d h->defined e=true->
   fits 128 (raw e)=true->qtEffect s op d xs (thrownResult s op e h).
Definition outcomes p s op r:Prop:=
 match opcode op with
 | Op_qt=>match args op with
   | d::xs=>if argumentsValid s xs then qtEffect s op d xs r else r=Unresolved
   | []=>r=Unresolved end
 | _=>dispatch p s op=r end.
Definition transition p s:Result->Prop:=
 match fetch p (pc s) with
 | Some op=>outcomes p s op
 | None=>fun r=>Unresolved=r end.
Theorem respects_nounwind s op d xs r:
 flag (hi d) 1=true -> qtEffect s op d xs r ->
 exists v h,r=normalResult s op v h /\ effects s d h /\ resultFits op v /\
            compatible h d v=true /\ postArgs s h v xs.
Proof.
 intros N H. destruct H;[eexists;eexists;repeat split;try eassumption;try reflexivity|congruence].
 all:unfold effects in *;intuition.
Qed.
