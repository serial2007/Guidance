(* The endpoint stores the actual root and the list of retained units.
   Undo restores both, retaining the document's line-ending basis. It
   always issues a new ticket, even on return to the same spelling. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor Native NativeEdit
 Rank Balance Selection Restriction Damage Origins Pieces Reload Lifetime
 WriteState WriteExec WriteCommit OwnerVersions FragmentState FragmentReplay
 HistorySelection RefHistoryProgram RefHistory SeriesProgram SeriesProjection
 SparseReplay DirectedHistory HistoryWalk.
Require SourceSurvival SeamReparse PageSplice TraceHistory.

Definition endpoint v point :=
 side (snapshotOf (WriteState.image (store v))) (pages v) point.
Definition saved base capacity i :=
 let s:=sideOf i in let root:=versionOf s in
 soundRoot root /\ snapshotOf root=root /\ length (content root)<=capacity /\
 SourceSurvival.Written base (content root) (originOf s).
Definition bound v i:=sideOf i=endpoint v (cursorOf (sideOf i)).
Definition restored ceiling v i :=
 let target:=sideOf i in let d:=versionOf target in let prior:=store v in
 OwnerVersions.version (storeAt (bump ceiling (stamp prior))
     (rootState (content d) (Pieces.spelling d) (cache d) (endingBasis (WriteState.image prior))))
     (originOf target).

Lemma bound_saved base ceiling capacity v i :
 validVersion base ceiling capacity v ->bound v i ->saved base capacity i.
Proof.
 intros [_ [R [L W]]] B. unfold saved. unfold bound in B. rewrite B.
 split;[exact R|]. split;[reflexivity|]. exact (conj L W).
Qed.
Lemma still_live doc seen :
 unchanged (stamp doc) seen ->
 liveAt (touch (stamp doc) (WriteState.image doc)) seen=true.
Proof.
 destruct seen as [actual|];[|contradiction]. intro E.
 unfold liveAt. cbn [touch issued]. destruct (SourceCall.equalTicket _ _);[reflexivity|].
 unfold unchanged in E. congruence.
Qed.
Theorem restore base ceiling capacity v target corr obs :
 validVersion base ceiling capacity v -> saved base capacity target ->
 unchanged (stamp (store v)) (atStart obs) ->
 unchanged (stamp (store v)) (atSwap obs) ->
 let w:=restored ceiling v target in
 doRestore ceiling corr obs (store v) (versionOf (sideOf target))=(true,Some (store w)) /\
 validVersion base ceiling capacity w /\ bound w target /\
 pages w=originOf (sideOf target) /\ raw w=content (versionOf (sideOf target)) /\
 precedes (stamp (store v)) (stamp (store w)) /\
 (forall read,SeamReparse.Reparsed read (raw w)).
Proof.
 intros [T _] [R [Id [L W]]] X Y w.
 split.
 - rewrite WriteCommit.restore_exact. cbv zeta. rewrite (still_live _ _ X),(still_live _ _ Y). reflexivity.
 - split.
   + split;[exact (bounded_counter T)|]. split;[exact R|exact (conj L W)].
   + split.
     * unfold bound,endpoint. change (sideOf target=
          side (snapshotOf (versionOf (sideOf target))) (originOf (sideOf target))
               (cursorOf (sideOf target))).
       rewrite Id. now destruct (sideOf target).
     * split;[reflexivity|]. split;[reflexivity|]. split;[apply advances|].
       intro read. exact (SeamReparse.rebuilt read (raw w)).
Qed.

Fixpoint stored base capacity (xs:list Image) :=
 match xs with []=>True|i::rest=>saved base capacity i /\ stored base capacity rest end.
Definition consistent base ceiling capacity v s t :=
 validVersion base ceiling capacity v /\ bound v (current s) /\ equivalent s t /\
 stored base capacity (past t) /\ stored base capacity (future t).
Lemma reverse base ceiling capacity v s t :
 consistent base ceiling capacity v s t ->
 consistent base ceiling capacity v (swap s) (swap t).
Proof.
 intros [V [B [E [P F]]]]. split;[exact V|]. split;[exact B|].
 split;[now apply flip|]. split;assumption.
Qed.
Lemma keep_stored base capacity xs :
 stored base capacity xs->forall n,stored base capacity (firstn n xs).
Proof.
 induction xs as [|x xs IH];intros H [|n];try exact I.
 split;[exact (proj1 H)|now apply IH,H].
Qed.
Theorem replay_one base ceiling capacity v s t n permit corr obs h tail :
 consistent base ceiling capacity v s t ->past s=h::tail ->
 orderedParts (length (rowsOf (current s))) 0 0 (parts h) permit=true ->
 unchanged (stamp (store v)) (atStart obs) ->
 unchanged (stamp (store v)) (atSwap obs) ->
 let u:=play n permit s in let w:=restored ceiling v (current u) in
 doRestore ceiling corr obs (store v) (versionOf (sideOf (current u)))=(true,Some (store w)) /\
 consistent base ceiling capacity w u (pop n t) /\
 precedes (stamp (store v)) (stamp (store w)) /\
 (forall read,SeamReparse.Reparsed read (raw w)).
Proof.
 intros [V [B [E [P F]]]] H G X Y u w.
 pose proof (replay n permit s t h tail E H G) as R. fold u in R.
 pose proof (proj1 R) as D.
 destruct t as [i prior next]. destruct prior as [|head_ ts].
 - pose proof (depth _ _ _ (proj1 (proj2 E))) as Zero. rewrite H in Zero. discriminate.
 - cbn [pop current] in D. destruct P as [K P].
   assert (Target:saved base capacity (current u)) by now rewrite D.
   destruct (restore _ _ _ _ _ corr obs V Target X Y) as [Call [Valid [Bound [_ [_ Tail]]]]].
   split;[exact Call|]. split;[|exact Tail].
   split;[exact Valid|]. split;[exact Bound|]. split;[exact R|].
   split;[exact P|]. apply keep_stored. split;[|exact F].
   pose proof (bound_saved _ _ _ _ _ V B) as Saved.
   rewrite (proj1 E) in Saved. exact Saved.
Qed.
Print Assumptions restore.
Print Assumptions replay_one.
