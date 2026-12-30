(* A document's logical identities are independent of its allocator.
   A valid slot is read by row and column. Aliases of a spanned cell
   report the column of their owner. Properties have distinct absent
   and present-zero representations. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender FragmentState.
Record CellInfo := cellInfo {
 validCell:bool; cellRow:nat; cellColumn:nat; rowSpan:nat; columnSpan:nat;
 cellStart:nat; cellLast:nat; endRank:nat;
 localObject:nat; cellProperties:nat
}.
Record Frame := frame {
 frameStart:nat; rowCount:nat; columnCount:nat; frameFormat:nat
}.
Record Site := site {
 blockRank:nat; blockPos:nat; totalBlocks:nat; grid:Frame; atCell:CellInfo
}.
Record ObservedRow := observedRow {
 usable:bool; rowStart:nat; listed:bool; sameFrame:bool
}.
Record Property := property {
 topPad:option nat; bottomPad:option nat; otherProperties:nat;
 hostIndex:nat; body:Blocks
}.
Record Slot := slot { column:nat; spanRows:nat; attributes:Property }.
Definition Contents := nat -> nat -> Slot.
Record Table := table {
 shape:Frame; objectIndex:nat; cells:Contents
}.
Record Target := target {
 rootRank:nat; targetRow:option nat; expectedRows:nat; expectedCols:nat
}.
Record Located := located {
 blockCount:nat; firstPosition:nat; atRank:option Table
}.
Inductive SavedShape :=
 | TableStyle (format:nat)
 | Paddings (properties:list (nat*Property)).
Record Geometry := geometry { address:Target; shapeData:SavedShape; start:nat; stop:nat }.
Definition setFrameStyle t fmt :=
 let g:=shape t in
 table (frame (frameStart g) (rowCount g) (columnCount g) fmt) (objectIndex t) (cells t).
Definition setContents t f := table (shape t) (objectIndex t) f.
Definition updateCell (data:Contents) rowNo col value : Contents :=
 fun i j=> if andb (Nat.eqb rowNo i) (Nat.eqb col j)
           then slot (column (data i j)) (spanRows (data i j)) value
           else data i j.
Definition sameData a b :=
 shape a=shape b /\ objectIndex a=objectIndex b /\ forall r c,cells a r c=cells b r c.

(* The root branch has a signed block number of -1. Its count fields are
   retained for the inverse but are not cursor coordinates. *)
Record Whole := whole {
 oldCount:nat; newCount:nat; selectionStart:nat; selectionEnd:nat;
 firstFormat:nat; firstFace:Initial; selected:Tape
}.

(* The two sides may refer to different documents. All equality
   observations crossing a document boundary are logical comparisons. *)
Record Edge := edge {
 lead:Site; nextSite:Site; totalUnits:nat; firstLength:nat;
 endValid:bool; lastRank:nat; lastEnd:nat;
 nextValid:bool; sameList:bool; sameTable:bool; nextFormat:nat; markerFormat:nat
}.
Record Extents := extents {
 oldSide:Edge; newSide:Edge; oldRows:list ObservedRow; newRows:list ObservedRow
}.
Inductive Scope :=
 | InCell (rank take put:nat)
 | AllFrames (take put:nat).
