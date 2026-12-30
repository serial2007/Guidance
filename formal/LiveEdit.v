(* Production side. No specification or cold render is invoked here. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Rendering StringEditor DirectUpdate FencedCommand
 SourceDisplay RenderModel LocalRows.
Definition changeRoot limit d command :=
 match command with
 | Input op=>invoke limit d op
 | Code sel wave lang edits=>
   let body:=editPayload limit (selectedBody d sel) edits in
   issue limit d sel (blockString body lang wave)
 end.
Record Editor := paired {
 store:Document; pixelsIn:Render
}.
Definition openFile c s :=
 paired (beginDocument s) (initialize c s).
(* The old frame owns the visible spelling. Only cursor, clipboard,
   composition and history come from the matching root, once. *)
Definition window m :=
 let d:=store m in
 let s:=asString (emit (structural (RenderModel.shown (pixelsIn m)))) in
 document (snapshot s (attentionAt d)) (undoStack d) (redoStack d) (clip d) (composition d).
Definition receive limit m e :=
 let '(c,cmd):=e in
 let paint:=LocalRows.repaint c limit (window m) (pixelsIn m) cmd in
 paired (changeRoot limit (store m) cmd) paint.
Fixpoint performAll limit m (events:list (Config*Action)) :=
 match events with []=>m|e::more=>performAll limit (receive limit m e) more end.
