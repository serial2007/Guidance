(* Join the two recovery loops by occurrence, not by candidate text.
   Buffer coordinates can differ from original coordinates and several
   adjacent inputs may have the very same spelling. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Native NativeEdit Operations Rendering StringEditor
 Rank Balance Selection Restriction Damage Reload Pieces Lifetime WriteState WriteExec
 GapProgram GapBinding GapProgress GapRoute RecoveryWindow RecoveryBounds SparseReplay
 RecoveryBatch IntermediateSeams OwnerVersions.
Require NoteOrder ReceiptSelection PublishedRuns SourceSurvival SeamReparse QtSlices.

Inductive Request :=
 | Hidden (a z:nat) (wire:Text) (obs:Live)
 | BodyInput (prior next:option nat) (missingLeft:bool) (block:Body)
             (render:Writers) (observer:Reader) (candidates:list Window) (obs:Live).
Definition prepare source r :=
 match r with
 | Hidden a z wire obs=>Fixed a z wire obs
 | BodyInput prior next missing block w read windows obs=>
   let '(a,z):=recover prior next (firstRaw block) (lastRaw block) missing false in
   Visible a z (fun l h=>bodyGap source l h w block read windows) obs
 end.
Definition describes source r i :=
 let a:=GapProgram.first i in let z:=GapProgram.past i in
 match r with
 | Hidden l h wire obs=>a=l /\ z=h /\ value i=wire /\ current i=obs
 | BodyInput _ _ _ b w read windows obs=>
   current i=obs /\ value i=bodyGap source a z w b read windows /\
   Delivery source a z w b read windows (value i) /\
   gridDelivery source a z b read windows (value i) /\
   (forall c,firstField b=Some c ->endCell c<atStop b ->
     let '(l,r):=zone source a z (firstRaw b) (lastRaw b) (erased b) in
     let '(x,y):=StructuralProgram.inner l r (firstRaw b) (lastRaw b) (erased b) in
     value i=tryAll source a z l r read windows
        (StructuralProgram.replaceInside source a z x y (liveGap source x y w b)))
 end.
Lemma derived source r i :
 resultOf (prepare source r) i ->
 GapProgram.first i<=GapProgram.past i ->GapProgram.past i<=length source ->
 describes source r i.
Proof.
 destruct r as [l h wire obs|p n missing b w read wins obs];[auto|].
 cbn [prepare]. destruct (recover _ _ _ _ _ _) as [a z].
 intros [E K] L R. split;[exact K|]. split;[exact E|]. rewrite E. pose proof (classified source (GapProgram.first i) (GapProgram.past i) w b read wins L R) as D.
 split;[exact D|]. split;[now apply (selected_grid _ _ _ _ _ _ _ _ D)|].
 intros c F X. exact (crosses_cell _ _ _ _ _ _ _ _ F X).
Qed.
Lemma ordered_at source ticket xs :forall cursor,
 authorizedInputs source ticket cursor xs ->
 forall l i t,xs=l++i::t -> GapProgram.first i<=GapProgram.past i /\ GapProgram.past i<=length source.
Proof.
 induction xs as [|h xs IH];intros cursor A [|j l] i t E;try discriminate.
 - cbn [app] in E. injection E as <- <-. cbn [authorizedInputs] in A. tauto.
 - cbn [app] in E. injection E as _ E.
   destruct A as [_ [_ [_ [_ [_ [_ T]]]]]]. exact (IH _ T _ i _ E).
Qed.

Lemma logical_bound source ticket xs :forall cursor,
 authorizedInputs source ticket cursor xs ->NativeEdit.legal source cursor (plan source cursor xs).
Proof.
 induction xs as [|h t IH];intros cursor A;[exact I|].
 destruct A as [P [Q [Z [L [R [_ T]]]]]].
 pose proof (count_gap P) as X. pose proof (count_gap Q) as Y.
 assert (D:length (selected source cursor (GapProgram.first h-cursor))=GapProgram.first h-cursor).
 { apply SourceCall.selected_size. rewrite X. apply le_bool. exact (trans Q Z). }
 assert (K:length (selected source (GapProgram.first h) (GapProgram.past h-GapProgram.first h))=
    GapProgram.past h-GapProgram.first h).
 { apply SourceCall.selected_size. rewrite Y. now apply le_bool. }
 cbn [plan NativeEdit.legal]. rewrite D,K,X,Y. auto.
Qed.

Definition pendingOf v requests:=map (prepare (raw v)) requests.
Definition issuedTo v requests:=bindRecovery (raw v) (pendingOf v requests).
Definition schedule v requests:=plan (raw v) 0 (issuedTo v requests).
Definition controls capacity v requests obs :=
 let source:=raw v in let ticket:=stamp (store v) in
 let rs:=pendingOf v requests in
 SourceCallProgram.hasLegacyFooter source=false /\
 NoteOrder.History source (NoteOrder.notes rs) /\ NoteOrder.live ticket rs /\
 peak (schedule v requests)<=capacity /\
 unchanged ticket (WriteState.atStart obs) /\ unchanged ticket (atSwap obs).
Definition receipts v requests w :=
 forall pre r post,requests=pre++r::post ->
 exists l i t,issuedTo v requests=l++i::t /\ length l=length pre /\
 describes (raw v) r i /\
 selected (raw w) (length (prefix (raw v) 0 l (GapProgram.first i))) (length (value i))=value i.
Lemma reported v requests w :
 authorizedInputs (raw v) (stamp (store v)) 0 (issuedTo v requests) ->
 positioned (raw v) (raw w) (pendingOf v requests) (issuedTo v requests) ->
 receipts v requests w.
Proof.
 intros A Positions pre r post E.
 assert (B:pendingOf v requests=map (prepare (raw v)) pre++
       prepare (raw v) r::map (prepare (raw v)) post).
 { unfold pendingOf. rewrite E,QtSlices.mapped_join. reflexivity. }
 destruct (Positions _ _ _ B) as [l [i [t [D [L [K W]]]]]].
 exists l,i,t. split;[exact D|]. split;[now rewrite ScopeBoundaries.map_length in L|].
 destruct (ordered_at _ _ _ _ A _ _ _ D) as [S Z].
 split;[exact (derived _ _ _ K S Z)|exact W].
Qed.

Definition actual capacity ceiling repair obs v requests rich :=
 publishGaps capacity ceiling repair obs (stamp (store v)) (WriteState.image (store v))
             (issuedTo v requests) rich.
Definition outcome base capacity ceiling repair obs v requests rich w :=
 let p:=schedule v requests in
 actual capacity ceiling repair obs v requests rich=Some (true,Some (store w)) /\
 validVersion base ceiling capacity w /\
 precedes (stamp (store v)) (stamp (store w)) /\
 receipts v requests w /\
 (forall i,i<length (raw v) ->kept (issuedTo v requests) i ->
   exists j,Outside.relocate p i=Some j /\ j<length (raw w) /\ Native.get (raw w) j=Native.get (raw v) i) /\
 respects v w p /\ SourceSurvival.RetainedAfter base (raw w) (pages w).
Theorem recover_version base capacity ceiling repair obs v requests rich :
 validVersion base ceiling capacity v ->
 controls capacity v requests obs ->
 outcome base capacity ceiling repair obs v requests rich
         (advanceVersion ceiling v rich (schedule v requests)).
Proof.
 intros [J [D [L W]]] [N [H [T [F [X Y]]]]].
 pose proof (NoteOrder.derived_grants _ _ _ H T) as A.
 fold (issuedTo v requests) in A.
 destruct (RecoveryBatch.publish capacity ceiling repair obs (stamp (store v))
    (WriteState.image (store v)) (pendingOf v requests) rich D N H T L F X Y)
   as [Call [Root [Fit [Position [Outside _]]]]].
 set (p:=schedule v requests). assert (B:before p=raw v) by exact (recovers _ _ _ _ A).
 destruct (PublishedRuns.bounded_root base capacity p (raw v) (pages v)
    B W L F (logical_bound _ _ _ _ A)) as [U Same].
 split;[exact Call|]. split.
 - split;[exact (bounded_counter J)|]. split;[exact Root|]. split;[exact Fit|exact (proj1 U)].
 - split;[apply advances|]. split;[apply reported;assumption|].
   split;[exact Outside|]. split;[|exact U]. split;[exact Same|].
   intros i j K x. eapply iff_trans;[exact (Same j x)|].
   exact (PublishedRuns.shifted_units _ _ _ K 0 (pages v) x).
Qed.
Print Assumptions recover_version.
