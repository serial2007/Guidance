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
Theorem notification_to_reopen paragraph bs (before:Text) old refs count earlier t later
    limit p l k r tail mo mn c payload cuts cfg nextCfg reverse :
  let ts:=tokens refs (units old) in
  let view:=wholeRead paragraph bs in
  let at_:=p+l in
  length before=p+l+1+r+tail -> length view=p+l+k+r+tail ->
  Nat.leb (length before) limit=true -> Nat.leb (length view) limit=true ->
  (mo=true -> tail=0) -> (mn=true -> tail=0) ->
  outside before view p (l+1+r) (l+k+r) ->
  retained (equalSlice (selected before) (selected view))
           (receipt at_ 1 k) p (l+1+r) (l+k+r) None=true ->
  ts=earlier++t::later -> count t=1 -> columns count earlier=at_ ->
  toRaw limit p l 1 k r tail mo mn (StringEditor.size old) (mapped count ts)=Some c ->
  writable limit old (beginAt c) (past c-beginAt c) payload=true ->
  let m:=afterWrite old cfg nextCfg limit reverse c payload in
  let disk:=diskOf cuts m in
  range limit before view p l 1 k r tail mo mn=Some (gap at_ 1 at_ k) /\
  splice before at_ 1 (boundedRead paragraph bs at_ k)=view /\
  units disk=flat_map slice earlier++units payload++flat_map slice later /\
  splice (units disk) (beginAt c) (length (units payload)) (slice t)=units old /\
  StringEditor.source (store m)=disk /\ StringEditor.source (window m)=disk /\
  shown (pixelsIn m)=reopen nextCfg disk /\ freshlyPaired cfg nextCfg old disk.
Proof.
  intros ts view at_ O N L M A B X G E K P C W m disk.
  assert (One:1<>0) by discriminate.
  destruct (@read_and_bind paragraph bs before limit p l 1 k r tail mo mn
     O N L M A B (or_introl One) X G) as [R Q].
  split;[exact R|]. split;[exact Q|].
  rewrite O in L. rewrite N in M.
  destruct (@qt_columns limit p l 1 k r tail mo mn (StringEditor.size old) (mapped count ts) c
      L M A B One C) as [x [y [_ [_ [_ [_ [_ [D [H U]]]]]]]]].
  assert (J:beginAt c<=past c) by (eapply trans;[apply le_S,le_n|exact D]).
  destruct (@write_bridge old cfg nextCfg limit reverse c payload cuts J (trans H U) W)
      as [S [T [F [_ [Z Y]]]]].
  destruct (@single_occurrence cfg nextCfg old refs count earlier t later limit p l k r tail
             mo mn c payload E K P L M A B C) as [I [Undo Fresh]].
  unfold disk,m. rewrite F. auto 9.
Qed.

(* A genuine separation. No theorem proving the same source was used on
   both sides can recover the user's intended payload on its own. *)
Lemma different_middle (l r a b:Text) : length a=length b -> a<>b ->
  l++a++r<>l++b++r.
Proof.
  intros L N H. pose proof (copy_exact l a r) as A.
  rewrite H,L,copy_exact in A. congruence.
Qed.
Theorem two_consistent_writes old cfg nextCfg limit reverse c a b cuts :
  beginAt c<=past c -> past c<=StringEditor.size old ->
  writable limit old (beginAt c) (past c-beginAt c) a=true ->
  writable limit old (beginAt c) (past c-beginAt c) b=true ->
  StringEditor.size a=StringEditor.size b -> a<>b ->
  let x:=afterWrite old cfg nextCfg limit reverse c a in
  let y:=afterWrite old cfg nextCfg limit reverse c b in
  shown (pixelsIn x)=reopen nextCfg (diskOf cuts x) /\
  shown (pixelsIn y)=reopen nextCfg (diskOf cuts y) /\
  diskOf cuts x<>diskOf cuts y.
Proof.
  intros P Q A B L N x y.
  destruct (@write_bridge old cfg nextCfg limit reverse c a cuts P Q A)
    as [_ [_ [X [_ [S _]]]]].
  destruct (@write_bridge old cfg nextCfg limit reverse c b cuts P Q B)
    as [_ [_ [Y [_ [T _]]]]].
  unfold x,y. rewrite X,Y. split;[exact S|]. split;[exact T|].
  intro E. apply (f_equal units) in E. unfold rewritten in E. rewrite !valid_splice in E.
  eapply different_middle;[exact L| |exact E].
  intro H. apply (f_equal asString) in H. now rewrite !exact_string in H.
Qed.

(* Rejected content is not a backup for a failed optional re-export.
   The old optional selection could have returned 'recorded' here. *)
Theorem live_on_mismatch recorded live :
  OwnerPath.reconcile false recorded live=live.
Proof. reflexivity. Qed.
Print Assumptions notification_to_reopen.
Print Assumptions two_consistent_writes.
Print Assumptions live_on_mismatch.
