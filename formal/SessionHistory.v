(* An edit and a history move operate on the previous result. The
   Session includes the committed raw root, its surviving runs, and
   both compact command stacks and their independent snapshot model. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Native NativeEdit Rendering StringEditor Rank Balance Selection Restriction Damage IndexedRows Origins Pieces Reload Lifetime WriteState WriteExec OwnerVersions FragmentState CellCutsProgram HistorySelection RefHistoryProgram RefHistory SeriesProgram SeriesProjection SparseReplay DirectedHistory HistoryWalk RestoreVersion HistoryPublication.
Require InputIntent IntentTransfer TraceHistory RecoveryInputs DirectPaste FencedCommand CapturedRows ReceiptProgram OwnerAcceptance EditedProgram
 SemanticProjection QtCalls OwnerPath SourceSurvival SeamReparse.

Inductive RecordMode :=
 | New (depth:nat) (schedule:Schedule Paragraph)
 | Join (before:Blocks) (prior now:Paragraph) (tail:Blocks)
        (head:Head) (sealed fresh:bool).
Definition target mode :=
 match mode with New _ q=>unitsAt Final q
 | Join pre _ y post _ _ _=>pre++y::post end.
Definition admissible s mode :=
 match mode with
 | New _ q=>TraceHistory.transition (blocks s) q
 | Join pre x _ post h sealed fresh=>
   blocks s=pre++x::post /\
   (exists old oldSide tail,past (compact s)=
      savedSide [span (atRank h) old (nextWidth h)] oldSide::tail) /\
   splitAt h (length pre) true 1 1 sealed fresh false=false
 end.
Definition installMode s mode w point :=
 match mode with
 | New depth q=>branch depth s q w point
 | Join _ _ _ _ _ _ _=>coalesced s (target mode) w point
 end.
Theorem install_exact base ceiling capacity s mode w point :
 invariant base ceiling capacity s ->validVersion base ceiling capacity w ->
 admissible s mode ->
 let t:=installMode s mode w point in
 invariant base ceiling capacity t /\ blocks t=target mode /\ doc t=w /\
 future (compact t)=[] /\ cursorOf (sideOf (current (compact t)))=restorePoint (target mode) point.
Proof.
 intros I V. destruct mode as [depth q|pre x y post h sealed fresh].
 - intro T. destruct (attach _ _ _ _ _ depth _ point I V T) as [A [B [C D]]].
   split;[exact A|]. split;[exact B|]. split;[reflexivity|auto].
 - intros [L [[old [side [tail P]]] M]].
   pose proof (continue _ _ _ _ _ pre x y post h old side tail sealed fresh point I V L P M) as [A _].
   split;[exact A|]. repeat split.
Qed.

(* Planned is a domain selector, not the result of a save. A missing
   local plan has no authority to consume even a prefix of the write. *)
Definition planned s c :=
 match ReceiptProgram.makePlan (view c) (length (raw (doc s))) true false with
 | Some bs=>match OwnerVersions.choose (doc s) c bs with
   | Some offer=>if EditedProgram.allOffered offer bs then Some (bs,offer) else None
   | None=>None end
 | None=>None end.
Definition resources limit capacity s c bs offer :=
 let v:=doc s in let emit:=OwnerAcceptance.payload offer in
 let p:=OwnerVersions.projected v bs emit in
 SourceCallProgram.hasLegacyFooter (raw v)=false /\ lease s (guards c) /\
 length (EditRender.after p)<=limit /\
 IntermediateSeams.peak (AdjacentOwners.pack p)<=capacity /\
 forall b,ReceiptSelection.member b bs->BoundPublication.encodableAt (raw v) emit b.
Theorem issue limit capacity s c bs offer :
 planned s c=Some (bs,offer) ->resources limit capacity s c bs offer ->
 authority limit capacity (doc s) c bs offer.
Proof.
 unfold planned. destruct (ReceiptProgram.makePlan _ _ _ _) as [plan|] eqn:M;[|discriminate].
 destruct (OwnerVersions.choose _ _ _) as [f|] eqn:G;[|discriminate].
 destruct (EditedProgram.allOffered _ _) eqn:A;[|discriminate]. intro E.
 injection E as <- <-. intros [N [[X Y] [S [P K]]]]. split;[exact M|].
 split;[exact G|]. split;[exact A|]. split;[exact N|].
 split;[exact X|]. split;[exact Y|]. exact (conj S (conj P K)).
Qed.

(* Both direct publication and the detached-fragment route retain
   the original clipboard owner. Passing through recovery is not a
   conversion from a structural input to an arbitrary text operation. *)
Inductive InputOrigin :=
 | LocalInput (command:InputIntent.Bound)
 | FragmentInput (revision:Lifetime.Ticket) (selection:IntentTransfer.Request).
Inductive Action:=
 | Edit (intent:InputOrigin) (k:CapturedRows.Dictionary) (mode:RecordMode) (point:Point) (input:Command)
 | Recover (intent:InputOrigin) (mode:RecordMode) (point:Point) (input:RecoveryInputs.Context)
 | Move (backward:bool) (depth:nat) (permit:Span Paragraph->nat->bool)
        (obs:Readings) (corr:WriteState.Reconcile)
 | Trim (back ahead:nat)
 | Insert (intent:IntentTransfer.Request) (mode:RecordMode) (point:Point) (input:DirectPaste.Input)
 | Present.
Definition resize {A:Type} back ahead (stack:Stacks A) :=
 stacks (current stack) (firstn back (past stack)) (firstn ahead (future stack)).
Definition trimmed back ahead s :=
 session (doc s) (resize back ahead (compact s)) (resize back ahead (full s)).
Theorem resize_exact base ceiling capacity s back ahead :
 invariant base ceiling capacity s ->
 invariant base ceiling capacity (trimmed back ahead s).
Proof.
 intros [V [B [[E [P F]] [A Z]]]]. split;[exact V|]. split;[exact B|]. split.
 - split;[exact E|]. split;apply DirectedHistory.limit;assumption.
 - split;apply keep_stored;assumption.
Qed.

Section Operations.
Variable paragraph limit capacity ceiling:nat.
Inductive Step : Session->Action->Session->Prop:=
 | publish s input_ k m point c bs offer :
    let cmd:=author k paragraph s (target m) c in
    admissible s m ->
    planned s cmd=Some (bs,offer) ->
    resources limit capacity s cmd bs offer ->
    Step s (Edit input_ k m point c)
      (installMode s m (committed ceiling (doc s) cmd bs offer) point)
 | recover s input_ m point c sites :
    admissible s m ->
    RecoveryInputs.bindings c paragraph (blocks s) (target m) (doc s)=Some sites ->
    RecoveryInputs.ready capacity c paragraph (blocks s) (target m) (doc s) sites ->
    Step s (Recover input_ m point c)
     (installMode s m (RecoveryInputs.nextVersion ceiling c paragraph (blocks s) (target m) (doc s) sites) point)
 | move s backward n permit obs corr :
    (allowed permit (HistoryPublication.orient backward s)=true ->lease s obs) ->
    Step s (Move backward n permit obs corr) (roll ceiling backward n permit s)
 | trim s a b:Step s (Trim a b) (trimmed a b s)
 | insert s input_ m point input next :
    admissible s m ->
    FencedCommand.encodable (raw (doc s)) ->
    DirectPaste.maximum input=limit ->limit<=capacity ->
    DirectPaste.execute ceiling (doc s) input=Some next ->
    Step s (Insert input_ m point input) (installMode s m next point)
 | present s :Step s Present s.

Definition Evidence base s a t :=
 match a with
 | Edit _ k m selectedPoint c=>
    let rows:=target m in let cmd:=author k paragraph s rows c in
    blocks t=rows /\ future (compact t)=[] /\
    cursorOf (sideOf (current (compact t)))=restorePoint rows selectedPoint /\
    exists bs offer,planned s cmd=Some (bs,offer) /\
       exact_delivery base limit capacity ceiling k paragraph s rows c bs offer (doc t)
 | Recover _ m selectedPoint c=>
    blocks t=target m /\ future (compact t)=[] /\
    cursorOf (sideOf (current (compact t)))=restorePoint (target m) selectedPoint /\
    RecoveryInputs.finished base capacity ceiling c paragraph (blocks s) (target m) (doc s) (doc t)
 | Move backward n permit obs corr=>
    if allowed permit (HistoryPublication.orient backward s) then
     doRestore ceiling corr obs (store (doc s)) (versionOf (sideOf (current (compact t))))=
       (true,Some (store (doc t))) /\
     precedes (stamp (store (doc s))) (stamp (store (doc t)))
    else t=s /\ play n permit (compact (HistoryPublication.orient backward s))=
                 compact (HistoryPublication.orient backward s)
 | Trim a b=>doc t=doc s /\ blocks t=blocks s /\
      past (compact t)=firstn a (past (compact s)) /\
      future (compact t)=firstn b (future (compact s))
 | Insert _ m selectedPoint input=>
    blocks t=target m /\ future (compact t)=[] /\
    cursorOf (sideOf (current (compact t)))=restorePoint (target m) selectedPoint /\
    DirectPaste.effect base ceiling (doc s) input (doc t)
 | Present=>t=s
 end.
Theorem one base s a t :
 invariant base ceiling capacity s -> Step s a t ->
 invariant base ceiling capacity t /\ Evidence base s a t /\
 (doc t=doc s \/ precedes (stamp (store (doc s))) (stamp (store (doc t)))).
Proof.
 intros I D. destruct D as [s req k m point c bs offer cmd A P R|s req m point c sites A B R|s backward n permit obs corr K|s a b|s req m point input next A E N C T|s].
 - pose proof (issue _ _ _ _ _ _ P R) as O.
   pose proof (observed_write _ _ _ _ k paragraph s (target m) c bs offer I O) as G.
   pose proof (proj1 (proj2 (proj1 G))) as V.
   destruct (install_exact _ _ _ _ m _ point I V A) as [U [B [W [F H]]]]. fold cmd in W.
   split;[exact U|]. split.
   + split;[exact B|]. split;[exact F|]. split;[exact H|].
     exists bs,offer. split;[exact P|]. cbv zeta. rewrite W. exact G.
   + right. rewrite W. apply advances.
 - pose proof (RecoveryInputs.derived_delivery base capacity ceiling c paragraph (blocks s)
           (target m) (doc s) sites (proj1 I) B R) as G.
   assert (V:validVersion base ceiling capacity
           (RecoveryInputs.nextVersion ceiling c paragraph (blocks s) (target m) (doc s) sites)).
   { destruct G as [ids [_ [_ [[_ [V _]] _]]]]. exact V. }
   destruct (install_exact _ _ _ _ m _ point I V A) as [U [L [W [F H]]]].
   split;[exact U|]. split.
   + split;[exact L|]. split;[exact F|]. split;[exact H|]. now rewrite W.
   + right. rewrite W. apply advances.
 - destruct (replay_checked _ _ _ backward n permit s obs corr I K) as [U [No Yes]].
   split;[exact U|]. cbn [Evidence]. destruct (allowed _ _) eqn:E.
   + destruct (Yes eq_refl) as [Call [Advance _]]. auto.
   + specialize (No eq_refl). split;[exact No|left;now rewrite (proj1 No)].
 - split;[now apply resize_exact|]. split;[repeat split|now left].
 - destruct (DirectPaste.validated base ceiling capacity limit _ _ _ (proj1 I) E N C T) as [V G].
   destruct (install_exact _ _ _ _ m _ point I V A) as [U [B [W [F H]]]].
   split;[exact U|]. split.
   + split;[exact B|]. split;[exact F|]. split;[exact H|]. now rewrite W.
   + right. rewrite W. change (precedes (DirectPaste.clock (doc s)) (DirectPaste.clock next)).
     rewrite (proj1 (proj2 (proj2 G))). apply advances.
 - split;[exact I|]. split;[reflexivity|now left].
Qed.

Inductive Steps:Session->list Action->Session->Prop:=
 | stop s:Steps s [] s
 | more s a u rest t:Step s a u ->Steps u rest t ->Steps s (a::rest) t.
Theorem run base s actions t :
 invariant base ceiling capacity s -> Steps s actions t ->
 invariant base ceiling capacity t /\
 (doc t=doc s \/ precedes (stamp (store (doc s))) (stamp (store (doc t)))).
Proof.
 intros I H. induction H as [s|s a u rest t D R IH];[auto|].
 destruct (one _ _ _ _ I D) as [U [_ A]]. destruct (IH U) as [T B].
 split;[exact T|]. destruct A as [E|E],B as [F|F].
 - left. congruence.
 - right. now rewrite <-E.
 - right. now rewrite F.
 - right. exact (later E F).
Qed.

Lemma cut prefix : forall s a rest t,
 Steps s (prefix++a::rest) t ->
 exists old next,Steps s prefix old /\ Step old a next /\ Steps next rest t.
Proof.
 induction prefix as [|h tail IH];intros s a rest t H;cbn [app] in H;inversion H;subst.
 - do 2 eexists. split;[constructor|]. split;eassumption.
 - match goal with Q:Steps _ _ _|-_=>destruct (IH _ a rest t Q) as [old [next [P T]]] end.
   exists old,next. split;[econstructor;eassumption|exact T].
Qed.
Definition checked base t :=
 invariant base ceiling capacity t /\
 current (compact t)=current (full t) /\
 versionOf (sideOf (current (compact t)))=snapshotOf (WriteState.image (store (doc t))) /\
 originOf (sideOf (current (compact t)))=pages (doc t) /\
 (forall read,SeamReparse.Reparsed read (raw (doc t))).
Lemma check base t : invariant base ceiling capacity t ->checked base t.
Proof.
 intro I. split;[exact I|]. destruct I as [_ [B [E _]]]. split;[exact (proj1 E)|].
 unfold bound in B. rewrite B. split;[reflexivity|]. split;[reflexivity|].
 intro read. exact (SeamReparse.rebuilt read _).
Qed.

Theorem every_action base rich ticket rows point actions t :
 Lifetime.legal ceiling ticket ->length base<=capacity ->
 let start:=initial base rich ticket rows point in
 Steps start actions t ->
 checked base t /\
 (forall prefix a rest,actions=prefix++a::rest ->
  exists s u,Steps start prefix s /\ Step s a u /\ Steps u rest t /\
   checked base s /\ Evidence base s a u /\ checked base u /\
   (doc u=doc s \/ precedes (stamp (store (doc s))) (stamp (store (doc u)))) /\
   (doc t=doc u \/ precedes (stamp (store (doc u))) (stamp (store (doc t))))).
Proof.
 intros L C start H. pose proof (cold base rich ticket rows point ceiling capacity L C) as I.
 split;[apply check;exact (proj1 (run _ _ _ _ I H))|].
 intros prefix a rest A. subst actions.
 destruct (cut prefix start a rest t H) as [s [u [P [D R]]]].
 pose proof (proj1 (run _ _ _ _ I P)) as S.
 destruct (one _ _ _ _ S D) as [U [E A]].
 exists s,u. split;[exact P|]. split;[exact D|]. split;[exact R|].
 split;[now apply check|]. split;[exact E|]. split;[now apply check|].
 split;[exact A|exact (proj2 (run _ _ _ _ U R))].
Qed.
End Operations.
Print Assumptions every_action.
