(* Closed image format for the IR. No domain operation, observation
   callback, or list of business obligations is supplied to the machine. *)
From Corelib Require Export Lists.ListDef Numbers.BinNums BinNums.IntDef
 Numbers.Cyclic.Int63.PrimInt63 Strings.PrimString.
Notation "[ ]" := nil.
Module I:=PrimInt63.
Module SText:=PrimString.
Definition Id:=I.int.
Local Open Scope uint63_scope.

Inductive Tag :=
 | Op_invalid | Op_suspend | Op_alloca | Op_start_life | Op_end_life
 | Op_getelementptr | Op_load | Op_store | Op_trunc | Op_zext | Op_sext
 | Op_ptrtoint | Op_inttoptr | Op_extractvalue | Op_insertvalue
 | Op_atomic_load | Op_atomic_store | Op_rmw_add | Op_rmw_sub | Op_rmw_xchg | Op_rmw_or
 | Op_uadd_overflow | Op_umul_overflow | Op_ctlz | Op_cttz
 | Op_qt | Op_indirect | Op_call | Op_invoke | Op_landingpad | Op_resume | Op_ret
 | Op_br | Op_phi | Op_switch | Op_select | Op_unreachable
 | Op_copy | Op_move | Op_fill | Op_assume | Op_expect | Op_trap
 | Op_add | Op_sub | Op_mul | Op_sdiv | Op_udiv | Op_srem | Op_urem
 | Op_and | Op_or | Op_xor | Op_shl | Op_lshr | Op_ashr
 | Op_cmp_eq | Op_cmp_ne | Op_cmp_ult | Op_cmp_ule | Op_cmp_ugt | Op_cmp_uge
 | Op_cmp_slt | Op_cmp_sle | Op_cmp_sgt | Op_cmp_sge | Op_fcmp | Op_tls | Op_fmath | Op_fpint | Op_library | Op_record | Op_catch | Op_narrow | Op_protect.
Record Relocation:=relocation {
 table:Id; displacementBytes:Id; functionSymbol:Id; signature:Id; entry:Id
}.
Record Program:=program {
 count:Id; pointers:SText.string; binary:SText.string; tagOf:Id->Tag; relocations:list Relocation;
 (* ABI argument widths of the observed definitions, indexed by entry
    and exit PC. Exits observe the indirect or direct result pointer. *)
 channels:list (Id*list Id)
}.
Record Arg:=arg {kind:Id; bits:Id; lo:Id; hi:Id}.
Record Instruction:=instruction {
 opcode:Tag; block:Id; dst:Id; width:Id;
 x:Id; y:Id; z:Id; args:list Arg
}.
Fixpoint natOf (fuel:nat) (i:Id):nat:=
 match fuel with
 | O=>O
 | S k=>if I.eqb i 0 then O else
   let n:=Nat.double (natOf k (I.lsr i 1)) in
   if I.eqb (I.land i 1) 0 then n else S n end.
Definition small:=natOf 32%nat.
Fixpoint integer (fuel:nat) (i:Id):Z:=
 match fuel with
 | O=>Z0
 | S k=>if I.eqb i 0 then Z0 else
   let n:=integer k (I.lsr i 1) in
   if I.eqb (I.land i 1) 0 then Z.double n else Z.succ_double n end.
Definition unsigned:=integer 32%nat.
Fixpoint offset (data:SText.string) (p:Id) (fuel:nat):Id:=
 match fuel with
 | O=>0
 | S k=>I.add (I.sub (SText.get data p) 40) (I.lsl (offset data (I.add p 1) k) 5) end.
Fixpoint readWord data (p:Id) (fuel:nat):Id*Id :=
 match fuel with
 | O=>(0,p)
 | S k=>
   let byte:=I.sub (SText.get data p) 40 in
   let more:=I.add p 1 in
   if I.ltb byte 32 then (byte,more) else
   let '(high,finish):=readWord data more k in
   (I.add (I.land byte 31) (I.lsl high 5),finish)
 end.
Definition field data p:=readWord data p 7%nat.
Fixpoint operands data p (n:nat):list Arg :=
 match n with O=>[]| S k=>
 let '(a,p):=field data p in let '(b,p):=field data p in
 let '(c,p):=field data p in let '(d,p):=field data p in
 arg a b c d::operands data p k end.
Definition fetch (code:Program) (pc:Id):option Instruction :=
 if negb (I.ltb pc (count code)) then None else
 let pos:=offset (pointers code) (I.mul pc 6) 6%nat in
 let data:=binary code in
 let '(size,pos):=field data pos in
 if orb (I.ltb size 7) (negb (I.eqb (I.mod (I.sub size 7) 4) 0)) then None else
 let '(op,pos):=field data pos in let '(b,pos):=field data pos in
 let '(d,pos):=field data pos in let '(w,pos):=field data pos in
 let '(i,pos):=field data pos in let '(j,pos):=field data pos in
 let '(k,pos):=field data pos in
 Some (instruction (tagOf code op) b d w i j k
                   (operands data pos (small (I.div (I.sub size 7) 4)))).
