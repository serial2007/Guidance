(* Observable data in the root-block and table branches. A format key is
   the complete immutable set of its logical properties. It is not a
   screen font, an index into a different document, or a style hash. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender.

(* Objects are single positions with independently recoverable payloads.
   The raw replacement character alone cannot identify a resource. *)
Inductive Payload :=
 | Plain
 | Picture (url alt title:Text) (metadata:nat)
 | Equation (tex:Text) (display:bool) (metadata:nat)
 | Custom (kind:nat) (data:Text).
Record Glyph := glyph { character:nat; face:nat; objectData:Payload }.

(* Frame identities are positions in the document, not QTextObject
   indices from the allocator of a different document. A table starts
   on its first cell. Unmodified text may itself contain U+FFFC. *)
Inductive Boundary :=
 | RootBreak
 | OpenGrid (rows columns gridFormat firstCellFormat:nat)
 | NextCell (rowNo columnNo rowSpan colSpan cellFormat:nat)
 | CloseGrid.
Record Initial := headerStyle { breakFace:nat; boundary:Boundary }.
Record Paragraph := paragraphOf {
  paragraph:nat; initial:Initial; letters:list Glyph
}.
Definition Blocks := list Paragraph.
Inductive Cell := Header (style:nat) (initialFace:Initial) | Ink (g:Glyph).
Definition Tape := list Cell.

(* The hidden first header and the terminal sentinel balance. Qt position
   i denotes the cut immediately AFTER cell i. Later headers represent
   the separators carrying the next block's initial character format. *)
Fixpoint tape (doc:Blocks) : Tape :=
 match doc with
 | []=>[]
 | b::rest=>Header (paragraph b) (initial b)::(map Ink (letters b)++tape rest)
 end.
Definition blockLength b := S (length (letters b)).
Fixpoint readBlock (doc:Blocks) i :=
 match doc,i with
 | [],_=>None
 | h::_,0=>Some h
 | _::rest,S k=>readBlock rest k
 end.
Fixpoint blockPosition (doc:Blocks) i :=
 match doc,i with
 | [],_=>0
 | _::_,0=>0
 | b::rest,S k=>blockLength b+blockPosition rest k
 end.

(* QTextDocumentFragment's first header is NOT part of the selection.
   The cursor erases the interval (a,z] in this representation. The
   owner of the surviving header is set separately by the C++ caller. *)
Definition fragmentCells (wire:Tape) a z := firstn (z-a) (skipn (S a) wire).
Definition fragmentEmpty (wire:Tape) :=
 match wire with []=>true|_=>false end.
Record Snapshot := snapshot {
 firstRank:nat; storedCount:nat; consume:nat;
 savedAnchor:nat; savedPoint:nat; savedParagraph:nat; savedInitial:Initial;
 savedCells:Tape; fragmentUnits:nat
}.

Require Import IndexedRows Pieces WriteState SourceCallProgram.
(* Distinguish a shared QString buffer from equal text held elsewhere.
   The size is read from the store, never from a claimed match flag. *)
Record Hook := hook {
 needsWrite:bool; loadingView:bool; pairActive:bool; alreadyUndone:bool;
 projected:bool; pendingSection:bool; draftChanged:bool; sameViews:bool;
 baselineHeld:bool; liveBuffer:nat; savedBuffer:nat; revertedBound:bool; editedBound:bool
}.
Definition heldSnapshot h host target :=
 sameSnapshot (length (content target)) (length (content (image host)))
   (savedBuffer h) (liveBuffer h).
Definition consistentBuffers h host target :=
 heldSnapshot h host target=true -> content target=content (image host).
Definition equalUnits (a b:Text) := if sameText a b then true else false.
Inductive Signal := Silent | Reverted | Edited.
Definition onRevert h := if revertedBound h then Reverted else Silent.
Definition onEdit h := if editedBound h then Edited else Silent.
Record Outcome := outcome { live:Live; dirty:bool; signal:Signal }.
