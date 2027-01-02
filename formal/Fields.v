(* A historical positional record is a sequence of source slices. A
   JSON decoder may validate the grammar, but never spells these slices. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations StringEditor NativeEdit Rendering Native
  Restriction Reload IndexedRows.
Set Implicit Arguments.

Require Import Metadata.
Fixpoint scanFields state (body:Text) : Rows :=
  match body with
  | [] => rows [] []
  | x::rest =>
    let after:=scanFields (next state x) rest in
    if comma state x then rows [] (headRow after::tailRows after)
    else rows (x::headRow after) (tailRows after)
  end.
Definition joinFields r :=
  headRow r ++ flat_map (fun v=>44::v) (tailRows r).

(* No top-level separator inside this item, and it leaves the scanner
   ready for the next item. All internal strings, nesting and whitespace
   are allowed. The whole-array round trip above needs no such premise. *)
Fixpoint field (s:Scanner) xs :=
  match xs with
  | [] => s=top
  | x::rest => comma s x=false /\ field (next s x) rest
  end.

Fixpoint wellDelimited items :=
  match items with []=>True | x::xs=>field top x /\ wellDelimited xs end.

Definition absent : Text := 110::117::108::108::[].
Fixpoint lookup (all:list Text) i :=
  match all,i with [] ,_=>absent | h::_,0=>h | _::rest,S n=>lookup rest n end.
Definition copy (all:list Text) (link:option nat) :=
  match link with None=>absent | Some i=>lookup all i end.

Definition encode xs :=
  match xs with []=>[] | h::rest=>joinFields (rows h rest) end.
Fixpoint identity (items:list Text) i :=
  match items with []=>[] | _::rest=>Some i::identity rest (S i) end.
