Require Export Memory.
Local Open Scope uint63_scope.

Definition bit b:=if b:bool then one else Z0.
Definition nonzero a:=negb (Z.eqb a Z0).
Definition flag flags n:=negb (I.eqb (I.land flags n) 0).
Definition binaryValue tag w flags a b:option Z:=
 let s:=signed w a in let t:=signed w b in
 let checked:=fun u v=>
   if andb (orb (negb (flag flags 2)) (fits w u))
           (orb (negb (flag flags 1)) (Z.eqb v (signed w v)))
   then Some (wrap w u) else None in
 let divok:=fun dividend divisor=>
   andb (nonzero divisor)
     (orb (negb (flag flags 4)) (Z.eqb (Z.rem dividend divisor) Z0)) in
 let overflow:=andb (Z.eqb s (Z.opp (Z.div2 (modulus w)))) (Z.eqb t (Zneg xH)) in
 let shiftok:=andb (Z.ltb b (unsigned w))
    (orb (negb (flag flags 4)) (Z.eqb a (Z.shiftl (Z.shiftr a b) b))) in
 match tag with
 | Op_add=>checked (Z.add a b) (Z.add s t)
 | Op_sub=>checked (Z.sub a b) (Z.sub s t)
 | Op_mul=>checked (Z.mul a b) (Z.mul s t)
 | Op_shl=>if Z.ltb b (unsigned w) then checked (Z.shiftl a b) (Z.shiftl s b) else None
 | Op_lshr=>if shiftok then Some (Z.shiftr a b) else None
 | Op_ashr=>if shiftok then Some (wrap w (Z.shiftr s b)) else None
 | Op_sdiv=>if andb (divok s t) (negb overflow) then Some (wrap w (Z.quot s t)) else None
 | Op_srem=>if andb (nonzero t) (negb overflow) then Some (wrap w (Z.rem s t)) else None
 | Op_udiv=>if divok a b then Some (Z.div a b) else None
 | Op_urem=>if nonzero b then Some (Z.modulo a b) else None
 | Op_and=>Some (Z.land a b) | Op_or=>Some (Z.lor a b) | Op_xor=>Some (Z.lxor a b)
 | Op_cmp_eq=>Some (bit (Z.eqb a b)) | Op_cmp_ne=>Some (bit (negb (Z.eqb a b)))
 | Op_cmp_ult=>Some (bit (Z.ltb a b)) | Op_cmp_slt=>Some (bit (Z.ltb s t))
 | Op_cmp_ule=>Some (bit (Z.leb a b)) | Op_cmp_sle=>Some (bit (Z.leb s t))
 | Op_cmp_ugt=>Some (bit (Z.ltb b a)) | Op_cmp_sgt=>Some (bit (Z.ltb t s))
 | Op_cmp_uge=>Some (bit (Z.leb b a)) | Op_cmp_sge=>Some (bit (Z.leb t s))
 | _=>None end.

Record Frame:=frame {
 regs:Registers; saved:Registers; previous:Id; current:Id; exception:option Value
}.
Record Return:=continuation {
 caller:Frame; target:Id; normal:Id; unwind:Id; fromBlock:Id
}.
Record State:=state {
 pc:Id; active:Frame; stack:list Return; ram:Heap; symbols:Addresses
}.
(* Only process data may enter the computation. No return value,
   instruction function, branch selector or equality oracle is supplied. *)
Record Input:=context {editor:Z; initialHeap:Heap; globals:Addresses}.
Definition beginFrame input:=frame input [] 0 0 None.
Definition initial input :=
 state 0 (beginFrame ((1,number (editor input))::[])) [] (initialHeap input) (globals input).
Definition enter f prev to e:=frame (regs f) (regs f) prev to e.
Definition assign f id v:=frame (bind (regs f) id v) (saved f) (previous f) (current f) (exception f).
Inductive Result:=Next (s:State) | Finish (value:bool) | Unresolved.
Definition depth s:=S (Datatypes.length (stack s)).
Definition continueAt s f target memory :=
 Next (state target f (stack s) memory (symbols s)).
Definition jump s b to:=continueAt s (enter (active s) b to None) to (ram s).

Fixpoint arguments g r xs key:option Registers:=
 match xs with []=>Some []|a::rest=>
 match operand g r a,arguments g r rest (I.add key 1) with
 | Some v,Some vs=>Some ((key,v)::vs)|_,_=>None end end.
Definition call s ins :=
 match arguments (symbols s) (regs (active s)) (args ins) 1 with
 | None=>Unresolved
 | Some params=>Next (state (x ins) (beginFrame params)
    (continuation (active s) (dst ins) (y ins) (z ins) (block ins)::stack s)
    (ram s) (symbols s)) end.
Definition returnTo s v:=
 match stack s with
 | []=>if defined v then Finish (Z.eqb (raw v) one) else Unresolved
 | k::rest=>
   let f:=assign (caller k) (target k) v in
   let resumed:=if I.eqb (unwind k) 0 then f else enter f (fromBlock k) (normal k) None in
   Next (state (normal k) resumed rest (popFrame (ram s) (depth s)) (symbols s)) end.
Fixpoint propagate e globals_ h ks:Result:=
 let h':=popFrame h (S (Datatypes.length ks)) in
 match ks with
 | []=>Unresolved
 | k::rest=>if I.eqb (unwind k) 0 then propagate e globals_ h' rest else
    let loc:=I.sub (unwind k) 1 in
    Next (state loc (enter (caller k) (fromBlock k) loc (Some e)) rest h' globals_) end.
Fixpoint searchPairs key xs :=
 match xs with a::b::tail=>if Z.eqb key (integer64 (lo a) (hi a)) then Some b else searchPairs key tail
 | _=>None end.
Fixpoint displacement g r xs :=
 match xs with
 | []=>Some Z0
 | a::m::tail=>match scalar g r a,displacement g r tail with
   | Some i,Some v=>Some (Z.add (Z.mul (signed (bits a) i) (signed 64 (integer64 (lo m) (hi m)))) v)
   | _,_=>None end
 | _=>None end.
Definition pointer h address delta inbounds :=
 let result:=Z.add address delta in
 if inbounds:bool then
  match locate (regions h) address Z0 with
  | Some r=>if contains r result Z0 then Some result else None
  | None=>if Z.eqb delta Z0 then Some address else None end
 else Some (wrap 64 result).

(* Single-thread projection. The previous word is the result. Its
   replacement and the register change form one indivisible transition. *)
Definition updateWord op w before delta:=
 wrap w (match op with
 | Op_rmw_add=>Z.add before delta | Op_rmw_sub=>Z.sub before delta
 | Op_rmw_or=>Z.lor before delta | _=>delta end).
Definition rmw s ins a b :=
 let f:=active s in let w:=width ins in let alignment:=x ins in
 let num:=scalar (symbols s) (regs f) in
 match num a,num b with
 | Some addr,Some delta=>
   if I.leb (bytes w) alignment then
    match load (ram s) addr w alignment with
    | Some old=>if defined old then
      match store (ram s) addr w alignment
              (number (updateWord (opcode ins) w (raw old) delta)) with
      | Some h=>continueAt s (assign f (dst ins) old) (I.add (pc s) 1) h
      | None=>Unresolved end else Unresolved
    | None=>Unresolved end else Unresolved
 | _,_=>Unresolved end.
Definition overflowPair op w a b total:=
 let n:=match op with Op_umul_overflow=>Z.mul a b|_=>Z.add a b end in
 let v:=putField (value Z0 (mask total)) (number n) 0 w in
 putField v (number (bit (negb (fits w n)))) w 1.
Fixpoint highBit (p:positive):Z:=match p with
 | xH=>Z0 | xO n | xI n=>nextZ (highBit n) end.
Definition bitIndex z:=match z with Zpos p=>highBit p | _=>Z0 end.
Definition zeroCount op w n :=
 if Z.eqb n Z0 then unsigned w else
 match op with
 | Op_cttz=>bitIndex (Z.land n (Z.opp n))
 | _=>Z.sub (unsigned w) (nextZ (bitIndex n)) end.

Definition dispatch (code:Program) (s:State) (ins:Instruction):Result :=
 let f:=active s in let g:=symbols s in let h:=ram s in
 let r:=regs f in let val:=operand g r in let num:=scalar g r in
 let after:=I.add (pc s) 1 in
 let put:=fun v=>continueAt s (assign f (dst ins) v) after h in
 let storeResult:=fun z=>match z with Some v=>put (number v)|None=>Unresolved end in
 let change:=fun mem=>match mem with Some m=>continueAt s f after m|None=>Unresolved end in
 let w:=width ins in let p:=x ins in let q:=y ins in
 match opcode ins,args ins with
 | Op_call,_ | Op_invoke,_=>call s ins
 | Op_indirect,a::tail=>match num a with
   | Some address=>if nonzero address then
      match resolveAddress g address p (relocations code) None with
      | Some fn=>call s (instruction Op_call (block ins) (dst ins) w fn q (z ins) tail)
      | None=>Unresolved end else Unresolved
   | None=>Unresolved end
 | Op_ret,[]=>returnTo s (number Z0)
 | Op_ret,a::[]=>match val a with Some v=>returnTo s v|None=>Unresolved end
 | Op_landingpad,_=>match exception f with Some v=>put v|None=>Unresolved end
 | Op_resume,a::[]=>match val a with Some v=>propagate v g h (stack s)|None=>Unresolved end
 | Op_unreachable,_ | Op_invalid,_ | Op_trap,_ | Op_suspend,_=>Unresolved
 | Op_br,[]=>jump s (block ins) p
 | Op_br,c::[]=>match num c with Some v=>jump s (block ins) (if nonzero v then p else q)
      |None=>Unresolved end
 | Op_switch,c::cases=>match num c with None=>Unresolved|Some v=>
     jump s (block ins) (match searchPairs v cases with Some a=>lo a|None=>p end) end
 | Op_phi,pairs=>match searchPairs (unsigned (previous f)) pairs with
     | None=>Unresolved
     | Some a=>match operand g (saved f) a with Some v=>put v|None=>Unresolved end end
 | Op_select,c::a::b::[]=>match num c with None=>Unresolved|Some v=>
    match val (if nonzero v then a else b) with Some t=>put t|None=>Unresolved end end
 | Op_alloca,a::[]=>match num a with None=>Unresolved|Some n=>
    match allocate h (depth s) (Z.mul n (unsigned p)) q with
    | Some (m,t)=>continueAt s (assign f (dst ins) (number t)) after m
    | None=>Unresolved end end
 | Op_start_life,a::[] | Op_end_life,a::[]=>
    match num a with None=>Unresolved|Some address=>
     change (lifetime h address (match opcode ins with Op_start_life=>true|_=>false end)) end
 | Op_atomic_load,a::[]=>match num a with
    | Some address=>if I.leb (bytes w) p then
      match load h address w p with
      | Some v=>if defined v then put v else Unresolved |None=>Unresolved end
      else Unresolved
    | None=>Unresolved end
 | Op_atomic_store,a::b::[]=>match num a,num b with
    | Some v,Some address=>if I.leb (bytes (bits a)) p then
        change (store h address (bits a) p (number v)) else Unresolved
    | _,_=>Unresolved end
 | Op_rmw_add,a::b::[] | Op_rmw_sub,a::b::[]
 | Op_rmw_xchg,a::b::[] | Op_rmw_or,a::b::[]=>rmw s ins a b
 | Op_free,a::[]=>match num a with Some addr=>change (release h addr)|None=>Unresolved end
 | Op_umul_overflow,a::b::[]|Op_uadd_overflow,a::b::[]=>
    match num a,num b with
    | Some u,Some v=>put (overflowPair (opcode ins) (bits a) u v w)
    | _,_=>Unresolved end
 | Op_ctlz,a::b::[]|Op_cttz,a::b::[]=>
    match num a,num b with
    | Some u,Some poison=>if andb (Z.eqb u Z0) (nonzero poison)
      then Unresolved else put (number (zeroCount (opcode ins) w u))
    | _,_=>Unresolved end
 | Op_load,a::[]=>match num a with None=>Unresolved|Some address=>
    match readAt code g h address w p with Some v=>put v|None=>Unresolved end end
 | Op_store,a::b::[]=>match val a,num b with
    | Some v,Some address=>change (store h address (bits a) p v)|_,_=>Unresolved end
 | Op_getelementptr,a::d::tail=>match num a,displacement g r tail with
    | Some addr,Some extra=>storeResult (pointer h addr
       (Z.add (signed 64 (integer64 (lo d) (hi d))) extra) (I.eqb p 1))
    | _,_=>Unresolved end
 | Op_extractvalue,a::[]=>match val a with Some v=>put (slice v p q)|None=>Unresolved end
 | Op_insertvalue,a::b::[]=>match val a,val b with
    | Some left_,Some field_=>put (putField left_ field_ p q)|_,_=>Unresolved end
 | Op_move,a::b::n::vol::[]|Op_copy,a::b::n::vol::[]|Op_fill,a::b::n::vol::[]=>
    match num a,num b,num n,num vol with
    | Some dest,Some source,Some size,Some v=>
       if nonzero v then Unresolved else
       let out:=match opcode ins with
       | Op_fill=>if nonzero size then storeBytes h dest size 1 (fun _=>number (wrap 8 source)) else Some h
       | Op_move=>transfer h dest source size true
       | _=>transfer h dest source size false end in
       match out with Some m=>continueAt s f p m|None=>Unresolved end
    | _,_,_,_=>Unresolved end
 | Op_expect,a::_=>match val a with Some v=>put v|None=>Unresolved end
 | Op_assume,a::[]=>match num a with Some v=>if nonzero v then continueAt s f p h else Unresolved
    |None=>Unresolved end
 | Op_sext,a::[]=>match num a with Some v=>put (number (wrap w (signed (bits a) v)))|None=>Unresolved end
 | Op_zext,a::[] | Op_trunc,a::[] | Op_inttoptr,a::[] | Op_ptrtoint,a::[]=>
    match num a with Some v=>put (number (wrap w v))|None=>Unresolved end
 | tag,a::b::[]=>match num a,num b with
    | Some u,Some v=>storeResult (binaryValue tag (bits a) p u v)|_,_=>Unresolved end
 | _,_=>Unresolved
 end.
