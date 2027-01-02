(* Detached re-reading of an edited repair range. RecoveryProgram follows
   Editor::noteLiteralEdit, leaveSourceLine and replaceSection. All checks
   before and after posting, including focus returning, are distinct. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations StringEditor Rank Balance MathProgram ScopeProgram ScopeNative Scopes FieldProgram TableFrameProgram RepairKernel RecoveryProgram.
Set Implicit Arguments.
Definition deliveredEvent grid single :=
  event true single false true false grid false false true true false.
Definition stationary grid :=
  event true true true true false grid false false true true false.
Definition returned grid :=
  event true true false true true grid false false true true false.

(* A cell is classified in its one-column inline host on every visit.
   A pipe, heading marker, fence or list prefix in standalone prose
   can have either verdict; neither is an input to the cell decision. *)
Definition fieldEvent e top paired u :=
  revisit e top paired 1 2 1 true (snd (solo u)) 1.

Definition showsRepair (prior next:bool) decision :=
  match decision with Install=>next | _=>prior end.

(* The presentation splice does not include the terminating separator
   after the last row. No LF, cell marker or repeated suffix is borrowed. *)

(* A single field related to the actual source command and projection.
   The old and new offsets come from independent parses. The E verdict
   is computed at the resulting field and is isolated from every other
   unit, independently of what the standalone parser thought. *)
