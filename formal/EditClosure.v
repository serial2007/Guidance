(* The live display reads an old frame and the event. One source root
   owns history. Only this proof imports the reference and both paths. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Rendering StringEditor NativeEdit SourceRows DirectUpdate
 RawSource SourceBlocks SourceLayers SourceDisplay UnitEffects
 MarkdownGrammar RenderModel FencedCommand FenceWriter FenceProgram SourcePriority
 ContainerProgram ScopeNative ScopeBoundaries Scopes.

Require Import LiveEdit LocalRows EditSpecification RowIntervals InputMethod IMEProgram.

Lemma previous_exact m : window m=store m.
Proof.
 unfold window. rewrite (attached m).
 cbn [freshView RenderModel.shown reopen structural].
 rewrite fence_string_exact,exact_string.
 now destruct (store m) as [[]].
Qed.
Lemma step_store limit m cfg cmd :
 store (receive limit m (cfg,cmd))=intent limit (store m) cmd.
Proof. apply operation_exact. Qed.
Lemma step_frame limit m cfg cmd :
 pixelsIn (receive limit m (cfg,cmd))=freshView cfg (source (store (receive limit m (cfg,cmd)))).
Proof. apply attached. Qed.
Lemma synchronized limit events : forall m,
 let live:=performAll limit m events in
 (parameters (pixelsIn live),store live)=requireAll limit (parameters (pixelsIn m)) (store m) events.
Proof.
 induction events as [|[cfg cmd] rest IH];intro m;[reflexivity|].
 cbn [performAll requireAll]. rewrite IH,step_store. reflexivity.
Qed.
Theorem display_only limit m cfg :
 let next:=receive limit m (cfg,Input Redraw) in
 store next=store m /\ window next=store m /\
 pixelsIn next=freshView cfg (source (store m)).
Proof.
 cbv zeta. rewrite previous_exact,step_frame,step_store. repeat split.
Qed.
Theorem unique_view m n :
 store m=store n -> parameters (pixelsIn m)=parameters (pixelsIn n) ->
 pixelsIn m=pixelsIn n.
Proof. intros D C. now rewrite (attached m),C,D, <-(attached n). Qed.

(* Adding a dependent attachment must not weaken exact undo/redo to
   equality of visible fields. Render is decidable, so its equality
   witnesses coincide constructively, without proof irrelevance. *)
Definition decide_render (a b:Render):{a=b}+{a<>b}.
Proof.
 repeat first [apply configEq|apply jobEq|apply sameItem|apply keyEq|decide equality].
Qed.
Definition chosen (a b:Render) (p:a=b):a=b:=
 match decide_render a b with left e=>e | right n=>False_rect _ (n p) end.
Lemma cancel_render a b (p:a=b) :eq_trans (eq_sym p) p=@eq_refl Render b.
Proof. destruct p. reflexivity. Qed.
Lemma choose_path a b (p:a=b):
 eq_trans (eq_sym (chosen a a eq_refl)) (chosen a b p)=p.
Proof. destruct p. apply cancel_render. Qed.
Lemma same_witness (a b:Render) (p q:a=b):p=q.
Proof.
 rewrite <-(choose_path a b p),<-(choose_path a b q). unfold chosen.
 destruct (decide_render a b);[reflexivity|contradiction].
Qed.
Theorem exact_state a b:(store a,pixelsIn a)=(store b,pixelsIn b)->a=b.
Proof.
 destruct a as [x i I],b as [y j J]. cbn [store pixelsIn]. intro E.
 injection E as -> ->. f_equal. apply same_witness.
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
 pose proof (synchronized limit events (openFile c s)) as S.
 change ((parameters (pixelsIn (performAll limit (openFile c s) events)),
          store (performAll limit (openFile c s) events))=requireAll limit c (beginDocument s) events) in S.
 cbv zeta. destruct (requireAll _ _ _ _) as [cfg target].
 injection S as Conf Doc. rewrite previous_exact,(attached (performAll limit (openFile c s) events)),Conf,Doc.
 cbn [freshView pixelsIn]. unfold readString. rewrite read_pieces,exact_string.
 pose proof (grammar_frame cfg (source target)) as G. rewrite initial_exact in G.
 cbn zeta in G. destruct G as [A [B [C T]]].
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 split;[apply derivation|]. split;[exact A|]. split;[exact B|]. split;[exact C|].
 split;[reflexivity|]. split;[exact T|].
 intros. unfold selection. now rewrite T,toolbar_exact.
Qed.
Print Assumptions unique_view.
Print Assumptions display_only.
Print Assumptions operation_exact.
Print Assumptions local_equals_reopened.
