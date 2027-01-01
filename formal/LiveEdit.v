(* The live display reads an old frame and the event. One source root
   owns history. Only this proof imports the reference and both paths. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Rendering StringEditor NativeEdit SourceRows DirectUpdate
 RawSource SourceBlocks SourceLayers SourceDisplay UnitEffects
 MarkdownGrammar RenderModel FencedCommand FenceWriter FenceProgram SourcePriority
 ContainerProgram ScopeNative ScopeBoundaries Scopes.

Require Import LocalRows EditSpecification RowIntervals InputMethod IMEProgram.

Definition changeRoot limit d command :=
 match command with
 | Input op=>invoke limit d op
 | Code sel wave lang edits=>
   let body:=editPayload limit (selectedBody d sel) edits in
   issue limit d sel (blockString body lang wave)
 end.
Theorem operation_exact limit d action :
 changeRoot limit d action=intent limit d action.
Proof.
 destruct action;[apply implemented_request|].
 cbn [changeRoot intent]. rewrite issue_refines,payload_exact.
 unfold literalForm,blockString. now rewrite exact_wire.
Qed.

Theorem splice_screen limit d sel v :
 localWrite limit d sel v=physical (units (source (change limit d sel v))).
Proof.
 unfold localWrite,unchanged,change. destruct (bounds _ _) as [[a n]|];[|reflexivity].
 destruct (writable _ _ _ _ _);[|reflexivity].
 cbn [source currentEnd textOf replace]. now rewrite valid_splice,exactly_local.
Qed.
Lemma paint_splice s a n v :
 physical (units (asString (splice (units s) a n (units v))))=
 spliceRows (units s) a n (units v).
Proof.
 change (units (asString (splice (units s) a n (units v)))) with (units (spliceString s a n v)).
 rewrite valid_splice. apply exactly_local.
Qed.
Lemma composition_rows limit d delta count v draft :
 imeRows limit d delta count v draft =
 physical (units (source (relativeInput limit d delta count v draft))).
Proof.
 rewrite <-ime_refines. unfold imeRows,invokeIME,unchanged.
 destruct (Nat.leb _ _);[|reflexivity]. destruct (IMEProgram.resolve _ _ _ _ _ _ _) as [p|];[|reflexivity].
 destruct (safeCuts _ _ _ _ _);[|reflexivity].
 unfold finishIME. rewrite InputMethod.projected. unfold replaceBoth.
 generalize (erased p). intros k.
 pose proof (valid_splice (source d) (IMEProgram.start p) (deleted p) EmptyString) as A.
 change (units (spliceString (source d) (IMEProgram.start p) (deleted p) EmptyString)=splice (units (source d)) (IMEProgram.start p) (deleted p) []) in A.
 rewrite <-A.
 destruct v,k;try reflexivity;cbn [placeDraft source currentEnd textOf replace];
   symmetry;apply paint_splice.
Qed.
Lemma paste_rows limit d sel :
 localPaste limit d sel=physical (units (source (paste limit d sel))).
Proof. unfold localPaste,paste. destruct (clip d);[reflexivity|apply splice_screen]. Qed.
Lemma local_agreement limit d cmd :
 windowRows limit d cmd=physical (units (source (intent limit d cmd))).
Proof.
 destruct cmd as [op|].
 - destruct op;cbn [windowRows intent send];try reflexivity;
   try apply splice_screen;try apply composition_rows;try apply paste_rows.
   + destruct (anchor selection),(focus selection);try reflexivity.
     destruct (andb _ _);reflexivity.
   + unfold pick. destruct (bounds _ _) as [[a [|n]]|];reflexivity.
   + unfold localWrite,pick,unchanged. destruct (bounds _ _) as [[a [|n]]|];try reflexivity.
     * destruct (writable _ _ _ _ _);[|reflexivity].
       unfold spliceRows. rewrite <-exactly_local. cbn [units words map app].
       now rewrite <-plus_n_O,take_drop.
     * destruct (writable _ _ _ _ _);[symmetry;apply paint_splice|reflexivity].
   + destruct (undoStack d);reflexivity.
   + destruct (redoStack d);reflexivity.
 - cbn [windowRows intent]. rewrite payload_exact. apply splice_screen.
Qed.
(* A render cache is usable only for this source and this configuration.
   The dependent field is erased at extraction. Opening or updating an
   Editor without the joint proof is ill typed, even for redraw or undo. *)
Record Editor := issueFrame {
 store:Document; pixelsIn:Render;
 attached:pixelsIn=freshView (parameters pixelsIn) (source store)
}.
Lemma opened c s : initialize c s=freshView (parameters (initialize c s)) (source (beginDocument s)).
Proof. exact (initial_exact c s). Qed.
Definition openFile c s:=issueFrame (beginDocument s) (initialize c s) (opened c s).

(* Read-back is an observation only. A command never consumes a second
   document reconstructed from its display. Both computations read store. *)
Definition window m :=
 let d:=store m in
 let s:=asString (emit (structural (RenderModel.shown (pixelsIn m)))) in
 document (snapshot s (attentionAt d)) (undoStack d) (redoStack d) (clip d) (composition d).
Lemma paint_bound limit m cfg cmd :
 let d:=store m in let old:=pixelsIn m in
 let next:=changeRoot limit d cmd in
 let paint:=LocalRows.repaint cfg limit d old cmd in
 paint=freshView (parameters paint) (source next).
Proof.
 cbv zeta. change (LocalRows.repaint cfg limit (store m) (pixelsIn m) cmd=
      freshView cfg (source (changeRoot limit (store m) cmd))).
 unfold LocalRows.repaint. rewrite (attached m),operation_exact,local_agreement. apply refresh_exact.
Qed.
Definition receive limit m e :=
 let '(cfg,cmd):=e in
 let d:=store m in
 issueFrame (changeRoot limit d cmd) (LocalRows.repaint cfg limit d (pixelsIn m) cmd)
         (paint_bound limit m cfg cmd).
Fixpoint performAll limit m (events:list (Config*Action)) :=
 match events with []=>m|e::more=>performAll limit (receive limit m e) more end.
