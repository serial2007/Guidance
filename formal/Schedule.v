(* Legal callback semantics. A ticket refers to one immutable request.
   Repeated delivery can repeat the notice but cannot rewrite that request.
   Neither completion order nor damage rectangle size is constrained. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations Rendering.
Set Implicit Arguments.

Record Stamp := tag { ownerId : nat; sourceRev : nat; configRev : nat; layoutRev : nat }.
Definition current (s t : Stamp) :=
  admit (Nat.eqb (ownerId s) (ownerId t))
        (Nat.eqb (sourceRev s) (sourceRev t))
        (andb (Nat.eqb (configRev s) (configRev t)) (Nat.eqb (layoutRev s) (layoutRev t))).

Record Notice := notice { request : Stamp; beginAt : nat; endAt : nat }.
Definition accepts s i event :=
  andb (current s (request event)) (contains (beginAt event) (endAt event) i).

(* At a fixed revision the immutable job supplies the value for that
   generation and row, not the Qt callback itself. Results of old jobs
   may differ arbitrarily. None represents an unmaterialized row. *)
Section Schedules.
Context {Value:Type}.
Variable job : Stamp -> nat -> Value.
Variable published : Stamp.
Variable i : nat.
Definition receive (old:option Value) event :=
  if accepts published i event then Some (job (request event) i) else old.
Fixpoint deliver (old:option Value) events :=
  match events with
  | [] => old
  | event::rest => deliver (receive old event) rest
  end.
Definition covers events :=
  fold_right (fun x acc => orb (accepts published i x) acc) false events.

End Schedules.

(* Per-row equality implies equality of the whole observed frame. In
   particular earlier jobs need not be cancelled and a reply may cover
   many more rows than requested. The coverage condition is liveness,
   independent of correctness and strictly weaker than a fixed order. *)
Fixpoint nthRow {A} (xs:list A) i : option A :=
  match xs,i with [],_ => None | x::_,0 => Some x | _::ys,S k => nthRow ys k end.

(* The same decision controls publication of a finished frame, a syntax
   job and a scaled bitmap. Recheck immediately before the side effect. *)
