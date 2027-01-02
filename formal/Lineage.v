(* Delayed annotations have a source occurrence, not a new ordinal.
   The index position is computed from the same changes as the spelling.
   A range crossing even one intervening edit has no old ownership. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Native NativeEdit Operations Rendering StringEditor
  Selection Restriction Rank Balance Bridge IndexedRows Pieces Reload Metadata BoundarySearch.
Set Implicit Arguments.
Fixpoint beginsAt (ds:list Delta) i :=
  match ds,i with
  | [],_=>None
  | Some (_,b,_,_)::_,0=>Some b
  | _::rest,S j=>beginsAt rest j
  | _,_=>None
  end.
Definition passed ds pos i :=
  match beginsAt ds i with Some b=>Nat.leb b pos | None=>false end.
Fixpoint rankAt (ds:list Delta) pos :=
  match ds with
  | Some (_,b,_,_)::rest => if Nat.leb b pos then S (rankAt rest pos) else 0
  | _=>0 end.
Fixpoint pastEnd (ds:list Delta) i x y :=
  match ds,i with
  | Some (a,b,n,k)::rest,S j=>pastEnd rest j (a+n) (b+k)
  | _,_ => (x,y) end.
Definition project ds x y q width limit i :=
  let '(a,b):=pastEnd ds i x y in
  if nearChange q width (beginsAt ds i) then None else originalFrom q width limit a b.
Definition ownership ds q width limit :=
  match partition (passed ds q) (S (length ds)) 0 (length ds) with
  | None=>None
  | Some i=>project ds 0 0 q width limit i
  end.

(* Character coordinates here are relative to the start of a plan.
   They identify intervals by construction, regardless of repeated text. *)
Inductive retained : Plan -> nat -> nat -> nat -> Prop :=
| TailRun t i w : i+w<=length t -> retained (Tail t) i i w
| Stay keep d v p i w : i+w<=length keep -> retained (Change keep d v p) i i w
| Beyond keep d v p i j w : retained p i j w ->
    retained (Change keep d v p) (length keep+length d+i) (length keep+length v+j) w.
Inductive inserted : Plan -> nat -> Prop :=
| Fresh keep d v p j : j<length v -> inserted (Change keep d v p) (length keep+j)
| More keep d v p j : inserted p j -> inserted (Change keep d v p) (length keep+length v+j).

Definition lookupPlan p a b q w limit :=
  let ds:=instructions a b p in project ds a b q w limit (rankAt ds q).

Require Import Fields Adjacent.

Definition ownerAt (positions:nat->nat) count original :=
  match original with
  | None=>None
  | Some q=>
    match partition (fun j=>Nat.ltb (positions j) q) (S count) 0 count with
    | None=>None
    | Some i=>if andb (Nat.ltb i count) (Nat.eqb (positions i) q) then Some i else None end end.
Definition ascending positions count :=
  forall i j, i<j -> j<count -> positions i<positions j.

Definition inheritAt (positions:nat->nat) (values:list Text) p j limit :=
  copy values (ownerAt positions (length values) (ownership (instructions 0 0 p) j 1 limit)).
