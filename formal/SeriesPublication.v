(* Composition at the serialized-history branch of UndoHistory::step.
   The block list is independent of the source root, projection marker
   and provenance. Coupling may include arbitrary hidden source metadata.
   No encoder or inverse read is used to define the desired endpoint. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel NativeEdit Transfer RefHistoryProgram RefHistory
 SeriesProgram SparseReplay SeriesProjection TraceHistory
 AuthoringProgram StopReplay IndexedRows Pieces Reload Lifetime WriteState WriteExec
 WriteCommit FragmentState FragmentProgram FragmentCommit.
Set Implicit Arguments.
Section Commit.
Variable A:Type.
Record Entry := entry {
 fragments:list (Span A); stopsAt:Stops; root:NativeRoot; provenance:nat
}.
Record View := view {
 rows:list A; placement:StopPosition; observed:NativeRoot; origin:nat
}.
Definition prepare v permit e :=
 match transferStop (placement v) (stopsAt e) with
 | None=>None
 | Some (next,back)=>
   match attempt (rows v) permit (fragments e) with
   | None=>None
   | Some (parts,inverse)=>
      Some ((parts,next,root e,provenance e),entry inverse back (observed v) (origin v))
   end
 end.
Definition transfer v permit src dst :=
 match nativeTransfer false src dst (prepare v permit) with
 | None=>None
 | Some ((parts,next,saved,id),rest,moved)=>
    Some (view (replayParts parts (rows v)) next saved id,rest,moved) end.
Definition notify cap repair readings host h v permit src dst :=
 match transfer v permit src dst with
 | None=>None
 | Some (restored,rest,moved)=>Some (restored,rest,moved,
      onRestored cap repair readings host h (observed restored)) end.
Definition issue (q:Schedule A) from to st version id :=
 entry (storeAll (unitsAt from q) (windows q from to 0)) st version id.
Theorem transfer_exact q from to st saved id current oldId src dst permit :
 windows q from to 0<>[] -> legalPlan q from to 0 0 permit ->
 transfer (view (unitsAt to q) (requireSide st) current oldId) permit
   (issue q from to st saved id::src) dst=
 Some (view (unitsAt from q) (restoreSide st) saved id,src,
   issue q to from (invertStops st) current oldId::dst).
Proof.
 intros N H. unfold transfer,nativeTransfer,prepare,issue,transferStop.
 change (historyStep false false) with true.
 cbn [placement stopsAt fragments rows]. rewrite aligned.
 pose proof (actual_snapshot q from to []) as C.
 pose proof (actual_snapshot q to from []) as B.
 cbn [app length] in C,B. rewrite C,B.
 assert (Q:attempt (unitsAt to q) permit (RefHistory.snapshot from to 0 q)=
   Some (RefHistory.snapshot from to 0 q,RefHistory.snapshot to from 0 q)).
 { pose proof (plan_ready q from to 0 0 permit H) as R.
   pose proof (captured q from to [] 0) as K. cbn [length app] in K.
   rewrite <-K. unfold attempt. destruct (RefHistory.snapshot from to 0 q) eqn:E.
   - destruct q;[contradiction|discriminate].
   - cbn [Nat.add] in R. now rewrite R. }
 rewrite Q. pose proof (replay_exact q from to []) as U. cbn [length app] in U.
 now rewrite U.
Qed.

Theorem protected v e src dst permit :
 placement v<>requireSide (stopsAt e) \/
 orderedParts (length (rows v)) 0 0 (fragments e) permit=false ->
 transfer v permit (e::src) dst=None.
Proof.
 unfold transfer,nativeTransfer,prepare,transferStop.
 change (historyStep false false) with true.
 destruct (sameStop _ _) eqn:S;[|reflexivity]. apply same_position in S.
 intros [N|N];[contradiction|]. unfold attempt. rewrite N.
 now destruct (fragments e).
Qed.

Theorem commit_exact (coupled:list A->NativeRoot->nat->Prop)
 q st target id liveId src dst permit cap repair readings host h :
 windows q Old Final 0<>[] -> legalPlan q Old Final 0 0 permit ->
 coupled (unitsAt Old q) target id -> coupled (unitsAt Final q) (image host) liveId ->
 consistentBuffers h host target -> dormant h=false ->
 soundRoot (image host) -> soundRoot target ->
 unchanged (stamp host) (atStart readings) -> unchanged (stamp host) (atSwap readings) ->
 let v:=view (unitsAt Final q) (requireSide st) (image host) liveId in
 let cmd:=issue q Old Final st target id in
 exists shown inverse result,
 notify cap repair readings host h v permit (cmd::src) dst=
   Some (shown,src,inverse::dst,result) /\
 rows shown=unitsAt Old q /\ coupled (rows shown) (observed shown) (origin shown) /\
 coupled (unitsAt Final q) (root inverse) (provenance inverse) /\
 installedCorrectly host target result.
Proof.
 intros N L C D B F U V X Y v cmd. unfold notify,v,cmd.
 rewrite transfer_exact by assumption. do 3 eexists.
 split;[reflexivity|]. split;[reflexivity|]. split;[exact C|].
 split;[exact D|]. apply active_correct;assumption.
Qed.

(* Even a successful fragment transfer cannot treat a stale write of
   different source bytes OR different cache metadata as a clean save. *)
Theorem stale_keeps_dirty cap repair readings host h target :
 consistentBuffers h host target -> dormant h=false ->
 (content (image host)<>content target \/ cache (image host)<>cache target) ->
 (~unchanged (stamp host) (atStart readings) \/ ~unchanged (stamp host) (atSwap readings)) ->
 dirty (onRestored cap repair readings host h target)=true.
Proof.
 intros C D E S. apply dirty_iff;[assumption|assumption|].
 unfold agreesWith. tauto.
Qed.

(* A complete-state observation may read any frame, list, format, object
   or hidden property. No decidable equality or text-only hash is needed. *)
Theorem every_observation {B:Type} (observe:list A->B) d u v :
 trace (historyAt d [] []) (historyAt d [] []) u v ->
 observe (now u)=observe (now v).
Proof. intro T. now rewrite (proj1 (cold_trace T)). Qed.
End Commit.
Print Assumptions commit_exact.
Print Assumptions protected.
Print Assumptions stale_keeps_dirty.
Print Assumptions every_observation.
