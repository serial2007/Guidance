Require Export Memory.
From Corelib Require Floats.SpecFloat Floats.FloatClass.
Local Open Scope uint63_scope.

Definition bit b:=if b:bool then one else Z0.
Definition nonzero a:=negb (Z.eqb a Z0).
Definition flag flags n:=negb (I.eqb (I.land flags n) 0).
(* LLVM binary64 comparison. For positive non-NaNs the biased exponent
   followed by the significand orders the magnitude, through +infinity.
   The two signed zero encodings have one rank. No host floating-point
   operation or environment setting is used by the interpreter. *)
Definition infinity64:=integer64 0 2146435072.
Definition sign64 word:=Z.leb (modulus 63) (wrap 64 word).
Definition magnitude64 word:=wrap 63 word.
Definition rank64 word:option Z:=
 let m:=magnitude64 word in
 if Z.ltb infinity64 m then None else
   Some (if sign64 word then Z.opp m else m).
Definition rankOrder a b :=
 match rank64 a,rank64 b with
 | Some x,Some y=>Some (Z.compare x y)
 | _,_=>None end.
(* LLVM CmpInst predicates are masks of {equal, greater, lower, unordered}. *)
Definition cmp64 mask_ a b :=
 flag mask_ (match rankOrder a b with
       | Some Eq=>1|Some Gt=>2|Some Lt=>4|None=>8 end).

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

Definition compareStep (applyPred:Id->Z->Z->bool) s i :=
 let f:=active s in let num:=scalar (symbols s) (regs f) in
 match args i with
 | a::b::[]=>if andb (andb (I.eqb (width i) 1) (I.ltb (x i) 16))
                   (andb (I.eqb (bits a) 64) (I.eqb (bits b) 64))
   then match num a,num b with
   | Some u,Some v=>continueAt s (assign f (dst i) (number (bit (applyPred (x i) u v))))
           (I.add (pc s) 1) (ram s)
   | _,_=>Unresolved end else Unresolved
 | _=>Unresolved end.

(* The symbol map is for the current invocation and thread. Resolving a
   TLS intrinsic reads that binding only. An unresolved or null address
   cannot be supplied by the observation hook. *)
Definition threadAddress s ins:option Z:=
 match args ins with
 | a::[]=>if andb (andb (I.eqb (width ins) 64) (I.eqb (bits a) 64))
             (andb (I.eqb (kind a) 2) (I.eqb (hi a) 0)) then
       match addressOf (symbols s) (lo a) with
       | Some n=>if andb (fits 64 n) (nonzero n) then Some n else None
       | None=>None end else None
 | _=>None end.
(* Pure Corelib specification. A non-unique NaN payload stops arithmetic.
   No host floating point, external rounding operation or NaN choice. *)
Module Binary64.
Import SpecFloat.
Definition precision:=unsigned 53.
Definition maximum:=unsigned 1024.
Definition mantissa:=modulus 52.
Definition decode bits :=
 let sign:=sign64 bits in
 let exponent:=Z.shiftr (magnitude64 bits) (unsigned 52) in
 let fraction:=wrap 52 bits in
 if Z.eqb exponent (unsigned 2047) then
   if Z.eqb fraction Z0 then S754_infinity sign else S754_nan
 else if Z.eqb exponent Z0 then
   match fraction with
   | Zpos m=>S754_finite sign m (Z.opp (unsigned 1074))
   | _=>S754_zero sign end
 else match Z.add mantissa fraction with
      | Zpos m=>S754_finite sign m (Z.sub exponent (unsigned 1075))
      | _=>S754_nan end.
Definition valueDec (a b:spec_float):{a=b}+{a<>b}.
Proof. repeat decide equality. Defined.
Definition signedBits sign magnitude:=
 if sign:bool then Z.add (modulus 63) magnitude else magnitude.
(* The leading bit of a normal significand supplies one biased-exponent
   unit. A subnormal shares the minimum exponent and has no leading bit. *)
Definition candidate n:option Z:=
 match n with
 | S754_nan=>None
 | S754_zero sign=>Some (signedBits sign Z0)
 | S754_infinity sign=>Some (signedBits sign infinity64)
 | S754_finite sign m e=>
   Some (signedBits sign (Z.add (Z.shiftl (Z.add e (unsigned 1074)) (unsigned 52)) (Zpos m)))
 end.
Definition encode n :=
 match candidate n with
 | Some word=>if andb (fits 64 word) (valid_binary precision maximum n)
   then if valueDec (decode word) n then Some word else None else None
 | None=>None end.
Lemma exact_word n w:encode n=Some w->
 fits 64 w=true /\ valid_binary precision maximum n=true /\ decode w=n /\ n<>S754_nan.
Proof.
 unfold encode. destruct (candidate n) as [word|] eqn:C;[|discriminate].
 destruct (fits 64 word) eqn:F;[|discriminate].
 destruct (valid_binary _ _ n) eqn:V;[|discriminate].
 destruct (valueDec _ _) as [E|];[|discriminate].
 injection 1 as <-. split;[exact F|]. split;[reflexivity|]. split;[exact E|].
 intro H;rewrite H in C;discriminate.
Qed.
Definition operands64 op a b :=
 if I.eqb op 1 then Some (SFadd precision maximum a b) else
 if I.eqb op 2 then Some (SFsub precision maximum a b) else
 if I.eqb op 3 then Some (SFmul precision maximum a b) else
 if I.eqb op 4 then Some (SFdiv precision maximum a b) else None.
(* Work with exact signed significands. Inexact wide integer conversions
   remain pending, rather than guessing a permitted rounding direction. *)
Definition exactInt n :=
 let v:=binary_normalize precision maximum n Z0 false in
 match v with
 | S754_zero false=>if Z.eqb n Z0 then Some v else None
 | S754_finite sign m e=>
   let den:=Z.max Z0 (Z.opp e) in
   let scaled:=Z.shiftl (cond_Zopp sign (Zpos m)) (Z.max Z0 e) in
   if Z.eqb scaled (Z.shiftl n den) then Some v else None
 | _=>None end.
Definition fromInt op w v :=
 if andb (I.ltb 0 w) (I.leb w 64) then
   if I.eqb op 5 then exactInt (signed w v) else
   if I.eqb op 6 then exactInt (wrap w v) else None
 else None.
Definition rounded op n :=
 match n with
 | S754_finite sign m e=>
   let power:=Z.max Z0 (Z.opp e) in
   let den:=pow2 power in
   let numerator:=Z.shiftl (Zpos m) (Z.max Z0 e) in
   let integral:=Z.shiftr numerator power in
   let residual:=Z.sub numerator (Z.mul integral den) in
   let step:=if I.eqb op 11 then andb (negb sign) (nonzero residual)
             else if I.eqb op 12 then andb sign (nonzero residual)
             else Z.leb den (Z.double residual) in
   let z:=cond_Zopp sign (if step then nextZ integral else integral) in
   binary_normalize precision maximum z Z0 sign
 | _=>n end.
(* Independent interval check on the actual normalized result. The
   comparison is in input units and covers exact halves on both sides. *)
Definition roundOK op before after :=
 match before with
 | S754_finite sign m e=>
   let scale:=Z.max Z0 (Z.opp e) in
   let unit:=pow2 scale in
   let input:=Z.shiftl (cond_Zopp sign (Zpos m)) (Z.max Z0 e) in
   let check:=fun z=>
      let residual:=Z.sub (Z.shiftl z scale) input in
      if I.eqb op 11 then andb (Z.leb Z0 residual) (Z.ltb residual unit)
      else if I.eqb op 12 then andb (Z.ltb (Z.opp unit) residual) (Z.leb residual Z0)
      else let doubled:=Z.double residual in
        if sign then andb (Z.leb (Z.opp unit) doubled) (Z.ltb doubled unit)
        else andb (Z.ltb (Z.opp unit) doubled) (Z.leb doubled unit) in
   match after with
   | S754_zero s=>andb (negb (xorb s sign)) (check Z0)
   | S754_finite s m' e'=>
     let z:=Z.shiftl (Zpos m') e' in
     andb (Z.eqb (Z.shiftl z (Z.max Z0 (Z.opp e')))
                 (Z.shiftl (Zpos m') (Z.max Z0 e'))) (check (cond_Zopp s z))
   | _=>false end
 | _=>if valueDec before after then true else false end.
Definition rounding op:=andb (I.leb 11 op) (I.leb op 13).
Definition roundedInput s i:option spec_float:=
 match args i with
 | a::[]=>if andb (rounding (x i)) (I.eqb (bits a) 64)
    then option_map decode (scalar (symbols s) (regs (active s)) a) else None
 | _=>None end.
Definition checkedRound op n:=
 let result:=rounded op n in
 if roundOK op n result then Some result else None.
Lemma checked_interval op n v:checkedRound op n=Some v->roundOK op n v=true.
Proof.
 unfold checkedRound. destruct (roundOK _ _ _) eqn:E;[|discriminate]. now injection 1 as <-.
Qed.
(* llvm.fmuladd permits contraction. Do not choose between the two
   evaluations. For a finite product add its unrounded significand to
   the third operand at their common exponent, then round only once. *)
Definition separate a b c:=SFadd precision maximum (SFmul precision maximum a b) c.
Definition contracted a b c :=
 match a,b,c with
 | S754_finite sa ma ea,S754_finite sb mb eb,S754_finite sc mc ec=>
   let exponent:=Z.add ea eb in let bottom:=Z.min exponent ec in
   let product:=Z.shiftl (Z.mul (Zpos ma) (Zpos mb)) (Z.sub exponent bottom) in
   let addend:=Z.shiftl (Zpos mc) (Z.sub ec bottom) in
   binary_normalize precision maximum
     (Z.add (cond_Zopp (xorb sa sb) product) (cond_Zopp sc addend)) bottom false
 | S754_finite _ _ _,S754_finite _ _ _,S754_zero _=>SFmul precision maximum a b
 | S754_zero _,_,_ | _,S754_zero _,_=>separate a b c
 | _,_,_=>S754_nan end.
Definition multiplyAdd a b c:=
 let v:=separate a b c in if valueDec v (contracted a b c) then Some v else None.
Lemma contraction a b c v:multiplyAdd a b c=Some v->
 v=separate a b c /\ v=contracted a b c.
Proof. unfold multiplyAdd. destruct (valueDec _ _);[intro;split;congruence|discriminate]. Qed.
Definition truncInteger a:option Z:=
 match decode a with
 | S754_zero _=>Some Z0
 | S754_finite sign m e=>Some (cond_Zopp sign (Z.shiftl (Zpos m) e))
 | _=>None end.
(* The class bits are those of LLVM FPClassTest. Unlike SFclassify, NaN
   payload bits are still available in the original representation. *)
Definition classBit word :Id:=
 match SFclassify precision (decode word) with
 | FloatClass.NaN=>if Z.ltb (wrap 52 word) (modulus 51) then 1 else 2
 | FloatClass.NInf=>4 | FloatClass.NNormal=>8 | FloatClass.NSubn=>16
 | FloatClass.NZero=>32 | FloatClass.PZero=>64 | FloatClass.PSubn=>128
 | FloatClass.PNormal=>256 | FloatClass.PInf=>512 end.
Definition integral s i:option Z:=
 let read:=scalar (symbols s) (regs (active s)) in
 match args i with
 | a::[]=>if andb (andb (I.eqb (x i) 8) (I.eqb (bits a) 64))
                   (andb (I.ltb 0 (width i)) (I.leb (width i) 64)) then
    match read a with Some input=>truncInteger input|None=>None end else None
 | a::m::[]=>if andb (andb (I.eqb (x i) 9) (I.eqb (width i) 1))
                     (andb (I.eqb (bits a) 64) (I.eqb (bits m) 32)) then
    match read a,read m with
    | Some input,Some filter=>Some (bit (nonzero (Z.land filter (unsigned (classBit input)))))
    | _,_=>None end else None
 | _=>None end.
Definition recoverInt i word :=
 if I.eqb (x i) 8 then signed (width i) word else wrap (width i) word.
Definition toInt s i:option Z:=
 match integral s i with
 | None=>None
 | Some n=>let bits:=wrap (width i) n in
   if Z.eqb (recoverInt i bits) n then Some bits else None end.
Definition ternary s i :=
 let read:=scalar (symbols s) (regs (active s)) in
 match args i with
 | a::b::c::[]=>if andb (andb (I.eqb (x i) 10) (I.eqb (bits a) 64))
                         (andb (I.eqb (bits b) 64) (I.eqb (bits c) 64)) then
   match read a,read b,read c with
   | Some u,Some v,Some w=>Some (decode u,decode v,decode w)
   | _,_,_=>None end else None
 | _=>None end.
Definition evaluate s i:option spec_float:=
 let read:=scalar (symbols s) (regs (active s)) in
 if I.eqb (width i) 64 then
 match ternary s i with
 | Some (u,v,w)=>multiplyAdd u v w
 | None=>match roundedInput s i with
 | Some n=>checkedRound (x i) n
 | None=>match args i with
 | a::b::[]=>if andb (I.eqb (bits a) 64) (I.eqb (bits b) 64) then
   match read a,read b with
   | Some u,Some v=>operands64 (x i) (decode u) (decode v)
   | _,_=>None end else None
 | a::[]=>match read a with
   | Some v=>if andb (I.eqb (x i) 7) (I.eqb (bits a) 64) then Some (SFopp (decode v)) else fromInt (x i) (bits a) v
   | None=>None end
 | _=>None end end end else None.
Definition compute s i:=match evaluate s i with Some n=>encode n | None=>None end.
End Binary64.
Module Narrow.
Import SpecFloat.
Definition precision:=unsigned 24.
Definition maximum:=unsigned 128.
Definition signWord b n:=if b:bool then Z.add (modulus 31) n else n.
Definition decode bits :=
 let sign:=Z.leb (modulus 31) (wrap 32 bits) in
 let exponent:=Z.shiftr (wrap 31 bits) (unsigned 23) in
 let fraction:=wrap 23 bits in
 if Z.eqb exponent (unsigned 255) then
   if Z.eqb fraction Z0 then S754_infinity sign else S754_nan
 else if Z.eqb exponent Z0 then
   match fraction with
   | Zpos m=>S754_finite sign m (Z.opp (unsigned 149))
   | _=>S754_zero sign end
 else match Z.add (modulus 23) fraction with
      | Zpos m=>S754_finite sign m (Z.sub exponent (unsigned 150))
      | _=>S754_nan end.
Definition rounded bits :=
 match Binary64.decode bits with
 | S754_finite sign m e=>binary_normalize precision maximum (cond_Zopp sign (Zpos m)) e sign
 | value_=>value_ end.
Definition candidate n:option Z:=
 match n with
 | S754_nan=>None
 | S754_zero sign=>Some (signWord sign Z0)
 | S754_infinity sign=>Some (signWord sign (Z.shiftl (unsigned 255) (unsigned 23)))
 | S754_finite sign m e=>
   Some (signWord sign (Z.add (Z.shiftl (Z.add e (unsigned 149)) (unsigned 23)) (Zpos m)))
 end.
Definition evaluate s i :=
 match args i with
 | a::[]=>if andb (I.eqb (bits a) 64) (I.eqb (width i) 32) then
      option_map rounded (scalar (symbols s) (regs (active s)) a) else None
 | _=>None end.
Definition encode n:=
 match candidate n with
 | None=>None
 | Some w=>if andb (fits 32 w) (valid_binary precision maximum n) then
    if Binary64.valueDec (decode w) n then Some w else None else None end.
Definition compute s i:=match evaluate s i with Some n=>encode n|None=>None end.
Lemma packed n w:encode n=Some w->
 fits 32 w=true /\ valid_binary precision maximum n=true /\ decode w=n /\ n<>S754_nan.
Proof.
 unfold encode. destruct (candidate n) as [word|] eqn:C;[|discriminate].
 destruct (fits 32 word) eqn:F;[|discriminate].
 destruct (valid_binary _ _ n) eqn:V;[|discriminate].
 destruct (Binary64.valueDec _ _) as [E|];[|discriminate].
 injection 1 as <-. split;[exact F|]. split;[reflexivity|]. split;[exact E|].
 intro H;rewrite H in C;discriminate.
Qed.
End Narrow.

(* A constant record is a sequence of scalar fields with independent
   relocations. Require a gapless partition from offset zero to width.
   The positions come from DataLayout, not the spelling of an initializer. *)
Definition fieldFits at_ total marker value_ :=
 let b:=bits value_ in
 andb (andb (I.eqb (kind marker) 1) (I.eqb (hi marker) 0))
 (andb (andb (I.eqb at_ (lo marker)) (I.eqb (I.mod b 8) 0))
       (andb (I.ltb 0 b) (andb (I.leb b 64) (I.leb (I.add at_ b) total)))).
Fixpoint collectFields gs rs total at_ fields acc:option Value:=
 match fields with
 | []=>if I.eqb at_ total then Some acc else None
 | marker::a::tail=>
   if fieldFits at_ total marker a then
     match operand gs rs a with
     | Some piece=>collectFields gs rs total (I.add at_ (bits a)) tail (putField acc piece at_ (bits a))
     | _=>None end
   else None
 | _=>None end.
Definition recordStore s i :=
 match args i with
 | destination::fields=>
   let g:=symbols s in let regs_:=regs (active s) in let total:=y i in
   match scalar g regs_ destination,collectFields g regs_ total 0 fields (number Z0) with
   | Some addr,Some v=>store (ram s) addr total (x i) v
   | _,_=>None end
 | _=>None end.

(* A catch-all that observes only the exception pointer must never
   synthesize the personality's selector. Leave the upper part undefined. *)
Definition caught (v:Value):=
 value (raw v) (Z.lor (missing v) (Z.shiftl (mask 64) (unsigned 64))).
Definition sameValue (a b:Value):{a=b}+{a<>b}.
Proof. repeat decide equality. Defined.
Definition catchWord (s:State):option Value:=
 match exception (active s) with
 | None=>None
 | Some v=>if sameValue (slice (caught v) 0 64) (slice v 0 64) then
    if defined (slice (caught v) 64 32) then None else Some (caught v)
   else None end.
(* No token value may be fabricated. The verified subset has a constant
   length, a statically allocated region, and no use of the result. *)
Record Pin:=pin {pinnedAddress:Z; pinnedSize:Z; pinnedBytes:Value}.
Definition frozenBytes h addr size:option Value:=
 match locate (regions h) addr size with
 | Some r=>if Nat.eqb (owner r) O then
   let v:=loadBytes (data r) addr (Z.to_nat size) in
   if defined v then Some v else None else None
 | None=>None end.
Definition pinAt s i:option Pin:=
 let read:=scalar (symbols s) (regs (active s)) in
 match args i with
 | size::address::[]=>match read size,read address with
   | Some n,Some p=>if andb (andb (I.eqb (kind size) 1) (I.eqb (kind address) 2))
       (andb (Z.ltb Z0 n) (Z.eqb n (unsigned (y i)))) then
       option_map (pin p n) (frozenBytes (ram s) p n) else None
   | _,_=>None end
 | _=>None end.

Definition dispatch (code:Program) (s:State) (ins:Instruction):Result :=
 let f:=active s in let g:=symbols s in let h:=ram s in
 let r:=regs f in let val:=operand g r in let num:=scalar g r in
 let after:=I.add (pc s) 1 in
 let put:=fun v=>continueAt s (assign f (dst ins) v) after h in
 let storeResult:=fun z=>match z with Some v=>put (number v)|None=>Unresolved end in
 let change:=fun mem=>match mem with Some m=>continueAt s f after m|None=>Unresolved end in
 let w:=width ins in let p:=x ins in let q:=y ins in
 match opcode ins,args ins with
 | Op_protect,_=>match pinAt s ins with
   | None=>Unresolved | Some _=>continueAt s f p h end
 | Op_record,_=>change (recordStore s ins)
 | Op_narrow,_=>storeResult (Narrow.compute s ins)
 | Op_fpint,_=>storeResult (Binary64.toInt s ins)
 | Op_fmath,_=>storeResult (Binary64.compute s ins)
 | Op_tls,_=>storeResult (threadAddress s ins)
 | Op_fcmp,_=>compareStep cmp64 s ins
 | Op_call,_ | Op_invoke,_=>call s ins
 | Op_indirect,a::tail=>match num a with
   | Some address=>if nonzero address then
      match resolveAddress g address p (relocations code) None with
      | Some fn=>call s (instruction Op_call (block ins) (dst ins) w fn q (z ins) tail)
      | None=>Unresolved end else Unresolved
   | None=>Unresolved end
 | Op_ret,[]=>returnTo s (number Z0)
 | Op_ret,a::[]=>match val a with Some v=>returnTo s v|None=>Unresolved end
 | Op_catch,_=>match catchWord s with Some v=>put v|None=>Unresolved end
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
