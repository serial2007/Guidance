(* The live display reads an old frame and the event. One source root
   owns history. Only this proof imports the reference and both paths. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Rendering StringEditor NativeEdit SourceRows DirectUpdate
 RawSource SourceBlocks SourceLayers SourceDisplay UnitEffects
 MarkdownGrammar RenderModel FencedCommand FenceWriter FenceProgram SourcePriority
 ContainerProgram ScopeNative ScopeBoundaries Scopes.

Require Import LiveEdit LocalRows EditSpecification RowIntervals InputMethod IMEProgram.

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
Lemma previous_exact c d : window (paired d (freshView c (source d)))=d.
Proof.
 unfold window. cbn [store pixelsIn freshView RenderModel.shown reopen structural].
 rewrite fence_string_exact,exact_string.
 now destruct d as [[]].
Qed.
Lemma synchronized limit events : forall c d,
 performAll limit (paired d (freshView c (source d))) events=
 let '(cfg,final):=requireAll limit c d events in paired final (freshView cfg (source final)).
Proof.
 induction events as [|[cfg cmd] rest IH];intros c d;[reflexivity|].
 cbn [performAll receive store pixelsIn requireAll]. rewrite previous_exact.
 unfold LocalRows.repaint. rewrite !operation_exact,local_agreement,refresh_exact. apply IH.
Qed.

Theorem local_equals_reopened (s:string) (events:list (Config*Action)) cuts c limit :
 let live:=performAll limit (openFile c s) events in
 let '(last,wanted):=requireAll limit c (beginDocument s) events in
 let disk:=readString (pieces cuts (units (source (store live)))) in
 store live=wanted /\ window live=wanted /\ disk=source wanted /\
 Derives disk (recognize disk) /\
 structural (RenderModel.shown (pixelsIn live))=classifiedSource disk /\
 sections (RenderModel.shown (pixelsIn live))=fragments (recognize disk) /\
 decisions (RenderModel.shown (pixelsIn live))=votes (recognize disk) /\
 RenderModel.shown (pixelsIn live)=reopen last disk /\
 tape (RenderModel.shown (pixelsIn live))=coldInk last disk /\
 (forall lo count, toolbar (selection lo count (RenderModel.shown (pixelsIn live)))=
    selectedBold (firstn count (skipn lo (coldInk last disk)))).
Proof.
 unfold openFile. rewrite initial_exact.
 replace (freshView c s) with (freshView c (source (beginDocument s))) by reflexivity.
 rewrite synchronized. destruct (requireAll _ _ _ _) as [cfg target].
 rewrite previous_exact. cbn [store pixelsIn]. unfold readString. rewrite read_pieces,exact_string.
 pose proof (grammar_frame cfg (source target)) as G. rewrite initial_exact in G.
 cbn zeta in G. destruct G as [A [B [C T]]].
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 split;[apply derivation|]. split;[exact A|]. split;[exact B|]. split;[exact C|].
 split;[reflexivity|]. split;[exact T|].
 intros. unfold selection. now rewrite T,toolbar_exact.
Qed.
Print Assumptions operation_exact.
Print Assumptions local_equals_reopened.
