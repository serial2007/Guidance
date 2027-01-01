(* Semantic channels immediately before encoding. In particular Html
   below is what is handed to the HTML writer, not its tag syntax.
   The receiver may choose any of the four public channels. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations NativeEdit ScopeBoundaries SourceLex
 PublicProgram PublicClipboard PublicBlocks.
Require Paths Clipboard BlockSlice Kernel PublicSelection.

Record Selection:=selection {
 rectangular:bool; blocks:list Block; filename:Text->Text
}.
Definition slices s:=PublicSelection.exposedRows (rectangular s) (blocks s).
Definition fragment s:=flat_map PublicSelection.visiblePiece (slices s).
Definition files s:=map (PublicSelection.renamed (filename s)) (blocks s).
Theorem shared_occurrences s:
 PublicSelection.exposedRows (rectangular s) (files s)=slices s /\
 flat_map PublicSelection.visiblePiece (PublicSelection.exposedRows (rectangular s) (files s))=fragment s.
Proof. unfold files,fragment,slices. rewrite PublicSelection.same_selection. now split. Qed.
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
Lemma input_only s:observe (rendered s)=observe (flat_map renderedUnits (fragment s)).
Proof. rewrite detached_data. apply all_data. intro r. unfold htmlUnits,renderedUnits.
 destruct (isMath r);[|reflexivity]. unfold publicObject,lineBreak.
 rewrite normalize by reflexivity. apply visible,repeated_data,raw_tex.
Qed.
Theorem every_channel s q native private other otherPrivate f :
 external f ->
 packet s q native private f=packet s q other otherPrivate f /\
 (forall value,packet s q native private f=Some value -> observe value=observe (meaning s f)).
Proof.
 intro F. unfold packet,Clipboard.nativeClipboard,meaning. cbn zeta.
 destruct f;try contradiction;
 destruct (Kernel.copySource _ _), (labelsOnly (generatedPage q) (rich q) (singleImage q) (singleFormula q)), (imageOnly q),(rich q),(attachText q);
 split;try reflexivity;cbn [Paths.sourceMime Paths.md Paths.plain Paths.html orb negb];
 intros value H;try discriminate;injection H as H;subst value;
 first [apply all_plain|apply all_blocks|apply input_only].
Qed.
Theorem recently_opened s q native private :
 generatedPage q=true ->
 packet s q native private Plain=Some (asText s) /\
 packet s q native private Html=None /\
 packet s q native private Attachment=None /\
 packet s q native private PrivateRich=None.
Proof.
 intro G. unfold packet,Clipboard.nativeClipboard. rewrite G. cbn zeta.
 destruct (Kernel.copySource _ _);repeat split.
Qed.
Print Assumptions every_channel.
Print Assumptions recently_opened.
