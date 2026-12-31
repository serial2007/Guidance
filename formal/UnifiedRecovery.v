(* Ordinary single-object replacement on a bound inline scope. The old
   object must occur at the same ordinal in the immutable Qt projection.
   The new payload is a function of the selected live fragment stream.
   No free replacement string, successful lookup or proposed cut. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering NativeEdit StringEditor
 Rank Selection SourceMarkup LocationLoop DelimiterLocation DelimiterCuts
 DelimiterTrace QtSliceProgram QtSlices PlanProgram DeliveryProgram NotificationFrame
 OwnerPath ReceiptCut QtOwnership NotificationPairing OccurrenceClosure
 SourceDisplay LiveEdit RenderModel UnifiedPairing UnifiedClosure
 CellSpellingProgram CellSpelling RecoveryPath RecoveryTotal ObjectBinding RecoveryBridge.
Set Implicit Arguments.

Theorem recover_occurrence paragraph bs (before:Text) old refs count pre t post
    id observed pos limit p l k r tail mo mn cuts cfg nextCfg reverse
    isolated live rows proposals base runs prefix selectedAtoms suffix
    (encode:list Atom->string) :
  let ts:=tokens refs (units old) in
  let view:=wholeRead paragraph bs in
  let at_:=p+l in
  let selectedWire:=recover isolated live rows proposals at_ (at_+k) base runs
        (fun atoms=>units (encode atoms)) in
  length before=columns count ts -> length before=p+l+1+r+tail ->
  length view=p+l+k+r+tail ->
  Nat.leb (length before) limit=true -> Nat.leb (length view) limit=true ->
  (mo=true -> tail=0) -> (mn=true -> tail=0) ->
  outside before view p (l+1+r) (l+k+r) ->
  retained (equalSlice (selected before) (selected view)) (receipt at_ 1 k)
           p (l+1+r) (l+k+r) None=true ->
  ts=pre++t::post -> identityOf t=Some id -> count t=1 -> columns count pre=at_ ->
  RecoveryTotal.nth (project (entries ts 0) observed) (ordinal pre)=Some (Some pos) ->
  Failed isolated live rows proposals ->
  at_=base+length prefix -> k=length selectedAtoms ->
  all runs=prefix++selectedAtoms++suffix ->
  writable limit old (rawSize pre) (length (slice t)) (encode selectedAtoms)=true ->
  exists c,
    let m:=afterWrite old cfg nextCfg limit reverse c (asString selectedWire) in
    let disk:=diskOf cuts m in
    RecoveryTotal.nth observed (ordinal pre)=Some (Some id) /\
    beginAt c=pos /\ past c=pos+length (slice t) /\
    selectedWire=units (encode selectedAtoms) /\
    splice before at_ 1 (boundedRead paragraph bs at_ k)=view /\
    units disk=flat_map slice pre++selectedWire++flat_map slice post /\
    splice (units disk) pos (length selectedWire) (slice t)=units old /\
    StringEditor.source (store m)=disk /\ StringEditor.source (window m)=disk /\
    shown (pixelsIn m)=reopen nextCfg disk /\ freshlyPaired cfg nextCfg old disk.
Proof.
  intros ts view at_ value D O N L M A B X G E I K P Slot F S Len Data W.
  destruct (@total_single refs (units old) count pre t post E K) as [c [C [U Z]]].
  fold ts in C. rewrite <-D,O,P in C.
  assert (Finish:at_+k=base+(length prefix+length selectedAtoms)) by now rewrite S,Len,assoc.
  destruct (@projected_recovery refs (units old) pre t post id observed pos
       isolated live rows proposals at_ (at_+k) base runs (fun atoms=>units (encode atoms))
       prefix selectedAtoms suffix E I Slot F S
       Finish Data)
       as [Key _].
  apply (@object_at_iff ts pre t post id observed pos E I) in Slot as [_ [_ Pos]].
  assert (One:1<>0) by discriminate.
  assert (J:toRaw limit p l 1 k r tail mo mn (StringEditor.size old) (mapped count ts)=Some c).
  { unfold toRaw. rewrite O in L. rewrite N in M.
    rewrite (@qt_to_gap limit p l 1 k r tail mo mn L M A B (or_introl One)). exact C. }
  assert (End:past c=pos+length (slice t)).
  { rewrite Z,Pos,raw_join,raw_cons. unfold rawSize. cbn [flat_map length]. now rewrite zero. }
  assert (Wire:value=units (encode selectedAtoms)).
  { exact (@live_slice isolated live rows proposals at_ (at_+k) base runs
      (fun atoms=>units (encode atoms)) prefix selectedAtoms suffix F S Finish Data). }
  assert (Safe:writable limit old (beginAt c) (past c-beginAt c) (encode selectedAtoms)=true).
  { now rewrite U,End,Pos,sub_plus. }
  destruct (@notification_to_reopen paragraph bs before old refs count pre t post limit p l k r tail
    mo mn c (encode selectedAtoms) cuts cfg nextCfg reverse O N L M A B X G E K P J Safe)
    as [_ [Q [Written [Undo Rest]]]].
  exists c. rewrite Wire,exact_string. split;[exact Key|]. split;[congruence|].
  split;[exact End|]. split;[reflexivity|]. split;[exact Q|]. split;[exact Written|].
  rewrite U,<-Pos in Undo. auto.
Qed.
Print Assumptions recover_occurrence.
