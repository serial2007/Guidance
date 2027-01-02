(* Compose the receipt, occurrence, raw write and stable screen results.
   A caller does not get to supply a correct output document. This theorem
   deliberately exposes the remaining hypotheses on the column observer,
   Qt delivery, spelling and native transaction routing. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Rendering StringEditor NativeEdit Rank Balance Selection
  SourceRows SourceCall SourceMarkup SourceDisplay MarkdownGrammar RenderModel
  FencedCommand LocalRows LiveEdit EditSpecification EditClosure
  QtSliceProgram QtSlices PlanProgram DeliveryProgram NotificationFrame
  OwnerKernel OwnerPath OwnerReplay QtOwnership ReceiptCut UnifiedPairing
  NotificationPairing.
Set Implicit Arguments.

Definition action reverse c payload :=
  LocalRows.Input (StringEditor.Write (StringEditor.choose reverse (beginAt c) (past c)) payload).
Definition afterWrite old cfg nextCfg limit reverse c payload :=
  performAll limit (openFile cfg old) [(nextCfg,action reverse c payload)].
Definition diskOf cuts m :=
  readString (pieces cuts (units (StringEditor.source (store m)))).

(* The edit policy may refuse an invalid seam or a size overflow. No
   hypothesis that an illegal Write has already succeeded is needed. *)
Theorem write_bridge old cfg nextCfg limit reverse c payload cuts :
  beginAt c<=past c -> past c<=StringEditor.size old ->
  writable limit old (beginAt c) (past c-beginAt c) payload=true ->
  let m:=afterWrite old cfg nextCfg limit reverse c payload in
  let result:=rewritten old c payload in
  StringEditor.source (store m)=result /\ StringEditor.source (window m)=result /\ diskOf cuts m=result /\
  Derives result (recognize result) /\
  shown (pixelsIn m)=reopen nextCfg result /\
  freshlyPaired cfg nextCfg old result.
Proof.
  intros L U V m result. apply le_bool in L,U.
  pose proof (local_equals_reopened old [(nextCfg,action reverse c payload)] cuts cfg limit) as H.
  cbn [requireAll intent action send] in H.
  assert (E:change limit (beginDocument old) (StringEditor.choose reverse (beginAt c) (past c)) payload=
     replace (beginDocument old) result (beginAt c+StringEditor.size payload)).
  { unfold change. change (StringEditor.source (beginDocument old)) with old.
    rewrite ordered_bounds by exact L. now rewrite U,V. }
  rewrite E in H. destruct H as [S [W [D [G [_ [_ [_ [P _]]]]]]]].
  unfold m,afterWrite,diskOf. rewrite D in G,P |- *. rewrite S,W.
  split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
  split;[exact G|]. split;[exact P|apply reparse_document].
Qed.

(* Link one observed Qt replacement, possibly wider than the intended
   edit on both sides, through the original ordinal to the logical Write.
   The native block observer is still needed to prove that count agrees
   with the column multiplicities of the actual rendered token stream. *)

(* A genuine separation. No theorem proving the same source was used on
   both sides can recover the user's intended payload on its own. *)

(* Rejected content is not a backup for a failed optional re-export.
   The old optional selection could have returned 'recorded' here. *)
