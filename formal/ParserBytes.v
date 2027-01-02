(* Refinement of Markdown::ParserBytes. The input is the actual sequence
   of UTF-16 units, not a pre-split list of scalars or supplied offsets. *)
From Corelib Require Import Lists.ListDef Init.Byte Init.Nat.
Require Import EditRender Operations StringEditor Rank Balance Restriction Damage Bridge
               ParserBytesProgram.
Set Implicit Arguments.
Local Set Warnings "-abstract-large-number".

Fixpoint bounded (s:Text) :=
 match s with []=>True | c::t=>c<65536 /\ bounded t end.

(* Parser input pointer walk. Each continuation contributes no UTF-16
   rank. An ASCII syntax byte can only come from that same original unit. *)
Definition trail b:=andb (Nat.leb 128 b) (Nat.ltb b 192).
Definition increment b:=if trail b then 0 else if Nat.leb 240 b then 2 else 1.
Fixpoint advance (bs:Text) :=
 match bs with []=>0 | b::rest=>increment b+advance rest end.

(* Prove the local array bound for any chunk size. Paired high/low
   units can overshoot the input window by exactly one, never the array. *)
Definition capacity k:=k*3+1.

(* A bounded expansion of the outer loop, where None denotes an
   incomplete run. The bound counts input units, not bytes. *)
Fixpoint produce fuel s : option Text :=
 match s with []=>Some [] | _::_=>
 match fuel with
 | 0=>None
 | S k=>let '(block,rest):=batchOf batch s in
        if Nat.leb (length block) (capacity batch) then
          match produce k rest with Some later=>Some (block++later) | None=>None end
        else None
 end end.
