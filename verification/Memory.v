(* Little-endian scalar storage. Initial bytes belong to the input.
   There is no lookup function that can manufacture missing bytes.
   Unsupplied addresses, undefined reads and invalid alignments stop
   reduction at the instruction that needs them. *)
Require Export Code.
Local Open Scope uint63_scope.
Definition one:=Zpos xH.
Definition pow2 w:=Z.shiftl one w.
Definition modulus w:=pow2 (unsigned w).
Definition mask w:=Z.sub (modulus w) one.
Definition wrap w a:=Z.land a (mask w).
Definition signed w a:=
 let n:=wrap w a in
 if Z.ltb n (Z.div2 (modulus w)) then n else Z.sub n (modulus w).
Definition integer64 a b :=Z.add (unsigned a) (Z.shiftl (unsigned b) (unsigned 32)).
Definition fits w value :=Z.eqb value (wrap w value).
Definition bytes w:=I.div (I.add w 7) 8.
Definition aligned p a:=andb (I.ltb 0 a) (Z.eqb (Z.modulo p (unsigned a)) Z0).
Definition nextZ n:=Z.add n one.

(* Retain undefined bits while constructing an aggregate by insertvalue. *)
Record Value:=value { raw:Z; missing:Z }.
Definition number x:=value x Z0.
Definition defined v:=Z.eqb (missing v) Z0.
Definition slice v shift width:=
 value (wrap width (Z.shiftr (raw v) (unsigned shift)))
       (wrap width (Z.shiftr (missing v) (unsigned shift))).
Definition putField old field shift width :=
 let s:=unsigned shift in
 let keep:=Z.sub (Zneg xH) (Z.shiftl (mask width) s) in
 let put:=fun before data=>Z.lor (Z.land before keep) (Z.shiftl (wrap width data) s) in
 value (put (raw old) (raw field)) (put (missing old) (missing field)).

Definition Registers:=list (Id*Value).
Fixpoint lookup regs key:option Value:=
 match regs with []=>None|(k,v)::rest=>if I.eqb k key then Some v else lookup rest key end.
Fixpoint bind regs key v:Registers:=
 match regs with []=>(key,v)::[]
 | (k,x)::rest=>if I.eqb key k then (k,v)::rest else (k,x)::bind rest key v end.
Definition Addresses:=list (Id*Z).
Fixpoint addressOf (env:Addresses) k :=
 match env with []=>None|(id,a)::rest=>if I.eqb k id then Some a else addressOf rest k end.
Definition operand (globals:Addresses) (regs:Registers) a:option Value:=
 if I.eqb (kind a) 0 then lookup regs (lo a) else
 if I.eqb (kind a) 1 then Some (number (integer64 (lo a) (hi a))) else
 if I.eqb (kind a) 2 then
   match addressOf globals (lo a) with
   | Some v=>let n:=Z.add v (unsigned (hi a)) in if fits 64 n then Some (number n) else None
   | None=>None end else
 if I.eqb (kind a) 3 then Some (value Z0 (mask (bits a))) else None.
Definition scalar globals regs a:option Z:=
 match operand globals regs a with
 | Some v=>if defined v then Some (wrap (bits a) (raw v)) else None
 | None=>None end.

Definition Data:=list (Z*Value).
Record Region:=region { base:Z; extent:Z; alive:bool; owner:nat; fromMalloc:bool; data:Data }.
Record Heap:=heap { regions:list Region; fresh:Z }.
Definition contains r p n:=
 andb (Z.leb (base r) p) (Z.leb (Z.add p n) (Z.add (base r) (extent r))).
Fixpoint locate blocks p n :=
 match blocks with
 | []=>None
 | r::rs=>if andb (alive r) (contains r p n) then Some r else locate rs p n end.
Fixpoint replaceRegion blocks new:=
 match blocks with []=>[]
 | r::rs=>if Z.eqb (base r) (base new) then new::rs else r::replaceRegion rs new end.
Definition replace h r:=heap (replaceRegion (regions h) r) (fresh h).
Definition lifetime h p active:option Heap :=
 let fix find rs:=match rs with []=>None|r::rest=>
 if Z.eqb (base r) p then Some (replace h (region p (extent r) active (owner r) false []))
 else find rest end in find (regions h).
Fixpoint removeFrame blocks depth :=
 match blocks with []=>[]|r::rs=>
 if Nat.eqb (owner r) depth then removeFrame rs depth else r::removeFrame rs depth end.
Definition popFrame h depth:=heap (removeFrame (regions h) depth) (fresh h).
Fixpoint separate rs p stop:=
 match rs with []=>true | r::rest=>
 andb (orb (Z.leb stop (base r)) (Z.leb (Z.add (base r) (extent r)) p))
      (separate rest p stop) end.
Definition allocate h depth size alignment:option (Heap*Z) :=
 let a:=unsigned alignment in
 let ptr:=Z.mul a (Z.div (Z.add (fresh h) (Z.sub a one)) a) in
 let limit:=Z.add ptr (Z.max one size) in
 if andb (andb (Z.ltb Z0 ptr) (fits 64 limit)) (separate (regions h) ptr limit)
 then Some (heap (region ptr size true depth false []::regions h) limit,ptr) else None.

Fixpoint fetchByte (bs:Data) p :=
 match bs with []=>value Z0 (mask 8)
 | (i,b)::tail=>if Z.eqb p i then b else fetchByte tail p end.
Fixpoint loadBytes bs p n:Value:=
 match n with O=>number Z0|S k=>
 let h:=loadBytes bs (nextZ p) k in let l:=fetchByte bs p in
 let join:=fun a b=>Z.lor (wrap 8 a) (Z.shiftl b (unsigned 8)) in
 value (join (raw l) (raw h)) (join (missing l) (missing h)) end.
Definition load h p w alignment:option Value :=
 let n:=bytes w in
 match locate (regions h) p (unsigned n) with
 | Some r=>if aligned p alignment then
    Some (slice (loadBytes (data r) p (small n)) 0 w) else None
 | None=>None end.
Fixpoint writeBytes bs p n (byte:Z->Value):Data:=
 match n with O=>bs|S k=>(p,byte p)::writeBytes bs (nextZ p) k byte end.
Definition storeBytes h p n alignment byte:option Heap:=
 match locate (regions h) p n with
 | None=>None
 | Some r=>if aligned p alignment then
    Some (replace h (region (base r) (extent r) true (owner r) (fromMalloc r)
          (writeBytes (data r) p (Z.to_nat n) byte))) else None end.
Definition store h p w alignment v :=
 if I.eqb (I.mod w 8) 0 then
   storeBytes h p (unsigned (bytes w)) alignment
     (fun off=>let n:=Z.mul (Z.sub off p) (unsigned 8) in
        value (wrap 8 (Z.shiftr (raw v) n)) (wrap 8 (Z.shiftr (missing v) n)))
 else None.
Definition transfer h to from n move :=
 if Z.eqb n Z0 then Some h else
 if orb move (orb (Z.leb (Z.add to n) from) (Z.leb (Z.add from n) to)) then
 match locate (regions h) from n with
 | Some r=>storeBytes h to n 1 (fun off=>fetchByte (data r) (Z.add from (Z.sub off to)))
 | None=>None end else None.

(* Constant table slots are relocated using the actual load address.
   No matching function is inferred from an object or method name. *)
Fixpoint slot (env:Addresses) atAddress links :=
 match links with []=>None |l::rest=>
 let next:=fun _ : unit =>slot env atAddress rest in
 match addressOf env (table l) with
 | Some a=>if Z.eqb atAddress (Z.add a (unsigned (displacementBytes l)))
           then Some (functionSymbol l) else next tt
 | None=>next tt end end.
Definition readAt p env h addr w alignment :=
 if andb (I.eqb w 64) (aligned addr alignment) then
  match slot env addr (relocations p) with
  | None=>load h addr w alignment
  | Some sym=>match addressOf env sym with Some v=>Some (number v)|None=>None end end
 else load h addr w alignment.
Fixpoint resolveAddress env addr sig links (found:option Id):option Id :=
 match links with
 | []=>found
 | l::rest=>
   let matches:=match addressOf env (functionSymbol l) with
    | Some a=>andb (Z.eqb addr a) (I.eqb (signature l) sig)
    | None=>false end in
   if matches then
    match found with
    | Some old=>if I.eqb old (entry l) then resolveAddress env addr sig rest found else None
    | None=>resolveAddress env addr sig rest (Some (entry l)) end
   else resolveAddress env addr sig rest found end.

(* Abstract C allocation lifetime. Only a live allocation base can be
   released. This is separate from proving the implementation of libc. *)
Definition release h address :=
 if Z.eqb address Z0 then Some h else
 match locate (regions h) address one with
 | None=>None
 | Some r=>if andb (fromMalloc r)
                    (andb (Nat.eqb (owner r) O) (Z.eqb address (base r)))
           then Some (replace h (region address (extent r) false O false []))
           else None end.
