(* Desired string semantics. No reference to the production writer. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Rendering StringEditor FencedCommand FenceProgram LocalRows.
(* The reference is a grammar production, with no call to the C++ writer
   or its generated expression. LF before the closer is mandatory even
   when there is no printable character and no replacement notification. *)
Definition literalForm body lang wave :=
 let edge:=intendedEdge wave (units body) in
 asString ((edge++FenceProgram.token (units lang))++LF::(units body++LF::edge)).
Definition intent limit d command :=
 match command with
 | Input op=>send limit d op
 | Code sel wave lang edits=>
   let data:=expectPayload limit (selectedBody d sel) edits in
   change limit d sel (literalForm data lang wave)
 end.
Fixpoint requireAll limit c d (events:list (Config*Action)) :=
 match events with []=>(c,d)|(cfg,a)::more=>requireAll limit cfg (intent limit d a) more end.
