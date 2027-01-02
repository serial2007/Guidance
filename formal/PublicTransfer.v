(* Semantic channels immediately before encoding. In particular Html
   below is what is handed to the HTML writer, not its tag syntax.
   The receiver may choose any of the four public channels. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations NativeEdit ScopeBoundaries SourceLex
 PublicProgram PublicClipboard PublicBlocks.
Require Paths Clipboard Kernel PublicSelection.

Record Selection:=selection {
 rectangular:bool; blocks:list Block; filename:Text->Text
}.
Definition slices s:=PublicSelection.exposedRows (rectangular s) (blocks s).
Definition fragment s:=flat_map PublicSelection.visiblePiece (slices s).
Definition files s:=map (PublicSelection.renamed (filename s)) (blocks s).

Record Request:=request {
 generatedPage:bool; rich:bool; singleImage:bool; singleFormula:bool;
 imageOnly:bool; attachText:bool
}.
Definition rendered s:=prepareHtml (fragment s) 0 (flat_map raw (fragment s)).
Definition asText s:=plainText (rectangular s) (slices s).
Definition packet s q native private f:option Text:=
 let body:=asText s in
 let source:=any literalRow (slices s) in
 let every:=negb (any (fun b=>negb (literalRow b)) (slices s)) in
 let label:=labelsOnly (generatedPage q) (rich q) (singleImage q) (singleFormula q) in
 let actions:=Kernel.copySource source every in
 let output:=if label then Paths.sourceMime body false else
     if imageOnly q then Paths.mime [] None None (if rich q then Some native else None)
     else Paths.mime body (if rich q then Some (export (blocks s)) else None)
            (Some (rendered s)) (if rich q then Some native else None) in
 let data:=Clipboard.nativeClipboard source every (rich q) body output in
 match f with
 | Plain=>if orb actions (orb label (negb (imageOnly q))) then Some (Paths.plain data) else None
 | Markdown=>Paths.md data
 | Html=>Paths.html data
 | Attachment=>if orb actions (orb label (imageOnly q)) then None
              else if attachText q then Some (export (files s)) else None
 | PrivateMarkdown=>match Paths.internal data with Some _=>Some private |None=>None end
 | PrivateRich=>Paths.internal data end.
Theorem detached_data s:
 rendered s=flat_map htmlUnits (fragment s).
Proof.
 pose proof (html_input (fragment s) [] []) as H. cbn [app length] in H.
 now rewrite !append_nil in H.
Qed.
Definition meaning s f:=match f with
 | Plain=>flat_map visibleData (slices s)
 | Markdown=>if Kernel.copySource (any literalRow (slices s))
       (negb (any (fun b=>negb (literalRow b)) (slices s)))
    then flat_map visibleData (slices s) else flat_map original (blocks s)
 | Html=>flat_map renderedUnits (fragment s)
 | Attachment=>flat_map original (files s)
 | _=>[] end.
