(* Frontend semantics shared by all compiled functions. No Markdown
   cases. Registers are local SSA identifiers. Integers are unsigned
   bit patterns. Platform effects, objects and calls remain parameters. *)
From Corelib Require Import Lists.ListDef Numbers.BinNums.
Notation "[ ]" := nil.
Definition Site := (N*nat)%type.
Definition equal (a b:N):{a=b}+{a<>b}.
Proof. repeat decide equality. Defined.
Inductive Operand := reg (id:N) | bits (value:N).
Inductive Op :=
 | Primitive (opcode dst:N) (args:list Operand)
 | Merge (dst:N) (sources:list (N*Operand))
 | Select (dst:N) (cond yes no:Operand)
 | Compare (dst:N) (same:bool) (a b:Operand)
 | Branch (cond:Operand)
 | Dispatch (cond:Operand) (cases:list N)
 | Advance
 | Finish.
Definition Registers:=N->N.
Definition lookup (env:Registers) x:=match x with reg v=>env v |bits v=>v end.
Definition update (env:Registers) x value:Registers:=fun i=>if equal i x then value else env i.
Definition truth (v:N):=if equal v N0 then false else true.
Fixpoint incoming predecessor pairs:option Operand:=
 match pairs with []=>None | (source,x)::t=>
   if equal source predecessor then Some x else incoming predecessor t end.
Fixpoint index (key:N) (xs:list N) i :=
 match xs with []=>0|h::t=>if equal h key then i else index key t (S i) end.

(* The effects of unsupported instructions are not silently erased.
   Each invocation is identified by the frozen module, site, opcode and
   operands. The backend supplies a value, memory and successor rank.
   None explicitly reports a non-returning or unmodeled transfer. *)
Record Machine (A B:Type):=machine {
 memory:Type;
 start:A->memory*Registers;
 primitive:Site->N->list N->memory->option (memory*N*nat);
 observe:memory->Registers->B
}.
Arguments memory {A B}.
Arguments start {A B}.
Arguments primitive {A B}.
Arguments observe {A B}.
Record State {A B} (m:Machine A B):=state {
 heap:memory m; registers:Registers; predecessor:N
}.
Arguments state {A B}.
Arguments heap {A B m}.
Arguments registers {A B m}.
Arguments predecessor {A B m}.
Section Steps.
Context {A B:Type} (m:Machine A B).
Definition initial a:=let '(h,r):=start m a in state m h r N0.
Inductive Effect:=Stalled (at_:Site)|Resolved (out:State m) (slot:nat).
Definition Handler := Site->N->list N->memory m->option (memory m*N*nat).
Fixpoint step (handler:Handler) (block:N) (operations:list Op) (offset:nat)
 (entry:State m) (h:memory m) (r:Registers) (choice:nat):Effect :=
 let site:=(block,offset) in
 match operations with
 | []=>Resolved (state m h r block) choice
 | op::tail=>
   let more:=step handler block tail (S offset) entry in
   let put:=fun id v=>more h (update r id v) choice in
   let read:=lookup r in
   match op with
   | Merge id pairs=>
     match incoming (predecessor entry) pairs with
     | None=>Stalled site
     | Some x=>put id (lookup (registers entry) x) end
   | Select id c l z=>put id (read (if truth (read c) then l else z))
   | Compare id sense l z=>
     let same:=if equal (read l) (read z) then sense else negb sense in
     put id (if same then Npos xH else N0)
   | Branch c=>more h r (if truth (read c) then 0 else 1)
   | Dispatch c cases=>more h r (index (read c) cases 1)
   | Advance=>more h r 0
   | Finish=>more h r choice
   | Primitive code id args=>
     match handler site code (map read args) h with
     | Some (next,v,direction)=>more next (update r id v) direction
     | None=>Stalled site end
   end
 end.
Definition runBlock handler block operations s :=
 step handler block operations 0 s (heap s) (registers s) 0.
Definition execute:=runBlock (primitive m).
End Steps.
Arguments Stalled {A B m}.
Arguments Resolved {A B m}.
