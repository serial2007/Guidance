(* The unit of dispatch is the native document or a projected leaf.
   A marker is part of the same line, regardless of its alphabet or
   the ascent of the object next to it. No second translated pass is
   available at the body painter. Qt owns positioning and rasterization. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering NativeEdit Rank Balance
 Selection Restriction SparseReplay Bridge Adjacent ScopeBoundaries PaintPassProgram.
Set Implicit Arguments.

Fixpoint count rank (ns:list nat) :=
 match ns with
 | []=>0
 | n::rest=>if Nat.eqb n rank then S (count rank rest) else count rank rest
 end.

(* Each native callback can choose any list of glyphs and rectangles.
   The body compositor cannot crop the top of one glyph and translate
   it independently of the bottom or of an adjacent character. *)
Definition present {A} (layout:Pass->list A) calls := flat_map layout calls.

Require Import FrameProgram FrameLifetime.
(* Re-entrant painting may issue a new update. The old frame is never
   painted a second time to complete the gutter. Its overlay and its
   request for a future paint are separate actions. *)
Definition dispatchPhase off dirty cursor phase :=
 match phase with
 | FrameProgram.Body=>bodyPass off dirty cursor
 | Overlay | Refresh=>[] end.
Definition dispatchFrame owner before middle last off dirty cursor :=
 flat_map (dispatchPhase off dirty cursor) (inspected owner before middle last).

Require Import Rendering StringEditor LocalRows FencedCommand EditSpecification
 LiveEdit EditClosure SourceDisplay RenderModel.
(* The same published frame after an arbitrary sequence of model edits
   is handed to the single native pass and to the independent reopen.
   Nothing assumes equal pixels from two different layouts. *)

(* Rows are the ordered visible rows after the visibility and clip
   checks. A box names its geometry and block brush, never a glyph run.
   PreviousRow equals the last visible index precisely when the last
   row recorded a code background (visible indices strictly increase). *)
Record BackRow := backRow {
 verbatimRow:bool; hasPaper:bool; fixedPitch:bool;
 previousCode:bool; previousPaper:bool; validJoin:bool;
 inkBox:nat; joinBox:nat }.
Definition recordedRow r := PaintPassProgram.eligible (verbatimRow r) (hasPaper r).
Definition rowBands r := bands (verbatimRow r) (hasPaper r) (fixedPitch r)
 (previousCode r) (previousPaper r) (validJoin r) (inkBox r) (joinBox r).
Fixpoint underlay rows recorded empty lastRecorded sameNext nextBrush extends tail :=
 match rows with
 | []=>footer recorded empty lastRecorded sameNext nextBrush extends tail
 | r::rest=>rowBands r++underlay rest (orb recorded (recordedRow r)) false
    (recordedRow r) sameNext nextBrush extends tail
 end.
Definition noCode rows := fold_right (fun r ok=>andb (negb (verbatimRow r)) ok) true rows.

(* The underlay changes no background in an all-prose frame, even if
   the code footer and every damage/geometry observation are arbitrary. *)

(* A prose row in a mixed frame neither submits a box nor becomes a
   pending continuation. Other rows still retain their original joins. *)
