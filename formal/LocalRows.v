(* The live projection accepts a previous input state and a command.
   It has no argument for a new root, disk result or lexical oracle. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Rendering StringEditor RowIntervals IMEProgram InputMethod
 FenceLexer FenceProgram FencedCommand DirectUpdate RawSource RenderModel SourceDisplay.

Inductive Action :=
 | Input (operation:Request)
 | Code (selection:Selection) (wave:bool) (lang:string) (payloadEdits:list Request).
Definition selectedBody d bounds_ :=
 match bounds (source d) bounds_ with
 | None=>EmptyString
 | Some (p,n)=>selectString (source d) p n
 end.

(* The displayed splice retains whole rows on both sides. Only the
   last partial line on the left and first partial line on the right
   are joined to the newly typed characters. *)
Definition spliceRows old a n v :=
 let l:=firstn a old in let r:=skipn (a+n) old in
 fst (startAt l)++affected v l r++tailRows (split r).
Definition unchanged d := physical (units (source d)).
Definition localWrite limit d sel v :=
 let old:=source d in
 match bounds old sel with
 | None=>unchanged d
 | Some (a,n)=>
   if writable limit old a n v then spliceRows (units old) a n (units v)
   else unchanged d
 end.
Definition localPaste limit d sel :=
 match clip d with EmptyString=>unchanged d | v=>localWrite limit d sel v end.

Definition imeRows limit d delta removal v draft :=
 let s:=source d in
 if Nat.leb (StringEditor.size s) limit then
  match IMEProgram.resolve limit (StringEditor.size s) (focused d) delta removal (StringEditor.size v) (StringEditor.size draft) with
  | None=>unchanged d
  | Some p=>
   if safeCuts s (IMEProgram.start p) (deleted p) (target p) (erased p) then
    match v,erased p with
    | EmptyString,0=>unchanged d
    | _,_=>let remaining:=splice (units s) (IMEProgram.start p) (deleted p) [] in
           spliceRows remaining (target p) (erased p) (units v)
    end
   else unchanged d end
 else unchanged d.
Definition priorRows d history :=
 match history with
 | []=>unchanged d
 | endpoint::rest=>physical (units (textOf endpoint)) end.

(* Code is a structured input. This branch builds rows from the visible
   payload and its minimum delimiter. No call to the wire encoder. *)
Definition displayBlock body lang wave :=
 let opening:=intendedOpening wave (units body) (units lang) in
 let closing:=intendedEdge wave (units body) in
 asString (opening++LF::(units body++LF::closing)).
Definition windowRows limit d cmd :=
 match cmd with
 | Input (Write sel v)=>localWrite limit d sel v
 | Input (CommitText v)=>localWrite limit d (focused d) v
 | Input PasteHere=>localPaste limit d (focused d)
 | Input (PasteRange sel)=>localPaste limit d sel
 | Input (CutRange sel)=>localWrite limit d sel EmptyString
 | Input (InputMethodCommit rel count v draft)=>imeRows limit d rel count v draft
 | Input StepBack=>priorRows d (undoStack d)
 | Input StepForward=>priorRows d (redoStack d)
 | Input (ReplaceSource v) | Input (OpenSource v)=>physical (units v)
 | Input (CopyRange _) | Input (ComposeText _) | Input (Select _) | Input (SetAttributes _)
 | Input Store | Input DropComposition | Input Redraw | Input LeaveRow=>unchanged d
 | Code sel wave lang edits=>
   let body:=editPayload limit (selectedBody d sel) edits in
   localWrite limit d sel (displayBlock body lang wave)
 end.
Definition repaint c limit prior old cmd :=
 refresh c (windowRows limit prior cmd) old.
