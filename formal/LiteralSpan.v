(* Authorization for a literal subrange. A map can be non-injective,
   sparse, out of order, or stale. Never trust sortedness, the two end
   values, or merely equal-looking neighbours. *)
From Corelib Require Import Lists.ListDef.
Require Import Kernel EditRender Operations Rendering StringEditor NativeEdit Damage
  Rank FenceLookup Balance Selection.
Set Implicit Arguments.

Definition Offsets := list (option nat).
Fixpoint readOffset (xs:Offsets) i :=
  match xs,i with [],_=>None | h::_,0=>h | _::rest,S n=>readOffset rest n end.
Definition atSource xs i source :=
  match readOffset xs i with Some k=>Nat.eqb k source | None=>false end.
Fixpoint scanOffsets xs i n source :=
  match n with 0=>true | S k=>
    andb (atSource xs i source) (scanOffsets xs (S i) k (S source)) end.
Definition aligned xs i n source :=
  forall j, j<n -> readOffset xs (i+j)=Some (source+j).

(* An edit that owns the two neighbouring seams must have a witness
   from each existing neighbour too. An absent neighbour is permitted
   at the logical edge of a row, never in its interior. *)
Definition neighbours xs i n a :=
  andb (match i with
         | 0=>true
         | S prior=>match a with 0=>false | S offset=>atSource xs prior offset end end)
       (if Nat.ltb (i+n) (length xs) then atSource xs (i+n) (a+n) else true).
Definition literalRun (xs:Offsets) visible raw i n a strict :=
  andb (andb (Nat.eqb (length xs) visible) (permits 0 visible i n))
       (andb (permits 0 raw a n)
           (andb (scanOffsets xs i n a) (orb (negb strict) (neighbours xs i n a)))).
