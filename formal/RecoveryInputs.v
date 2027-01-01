(* The recovery plan is computed on the very same pair of history
   images installed by record or merge. The reader and local writers are
   observations. Neither supplies the source cut or the input length. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Native NativeEdit Operations Rendering StringEditor
 Rank Balance Selection Restriction Damage Origins Reload Pieces Lifetime WriteState
 WriteExec FragmentState GapProgram GapBinding GapRoute RecoverySites RecoveryState
 OwnerVersions IntermediateSeams.
Require ObjectDelivery CapturedRows ReceiptProgram ReceiptSelection QtSliceProgram BodyProjection
 NoteOrder NoteProgram RecoveryPath QtSlices RecoveryBatch SourceSurvival.

Definition visible p bs:=
 BodyProjection.body p (map (QtSliceProgram.unitAt p) (CapturedRows.rawBlocks p bs)).
Definition viewAt p old now xs v:=
 let units:=CapturedRows.rawBlocks p now in
 ReceiptProgram.viewOf (visible p old) units (length units) (observed xs)
    (ReceiptProgram.lines v) (ReceiptProgram.tableAt v) (ReceiptProgram.blockAt v)
    (ReceiptProgram.successors v) (ReceiptProgram.oldGrid v) (ReceiptProgram.lineOffset v).
Record FieldData:=fieldData {
 firstLine:Row; finalLine:Row; exposure:bool; oldFence:bool; walk:list Row;
 fieldAt:option GapRoute.Cell; alternatives:list Window
}.
Record Context:=context {
 retained:list GapBinding.retained;
 meta:ReceiptProgram.View;
 column:GapBinding.Map;
 witnesses:GapBinding.Delta->FieldData;
 slots:list Address; code:RecoveryPath.CodeEdges;
 otherWriters:Writers; objectFields:CellSpellingProgram.Meta->ObjectRange.Properties;
 dictionary:CapturedRows.Dictionary; pure:bool;
 reparse:Text->Blocks;
 currentAt:InputSite->Live;
 commitChecks:Readings; repair:WriteState.Reconcile; rich:Text
}.
Definition isolatedRow previousText nextText d :=
 let first:=previous previousText (oldFirst d) in
 let stop:=following previousText (oldLimit d) in
 splice (selected previousText first (stop-first))
   (oldFirst d-first) (oldLimit d-oldFirst d)
   (selected nextText (newFirst d) (newLimit d-newFirst d)).
Definition query c p old now d :=
 let f:=witnesses c d in
 let lo:=pos (firstLine f) in let hi:=pos (finalLine f) in
 let read:=CapturedRows.capture (dictionary c) (pure c) p in
 reader (isolatedRow (visible p old) (visible p now) d)
   (selected (visible p now) lo (hi+length (units (finalLine f))-lo))
   (read (CapturedRows.between lo hi 0 now))
   (fun wire=>let found:=reparse c wire in (visible p found,read found)).
Definition rowInput c p old (source:Text) d :=
 let cuts:=bounds (length source) (length (visible p old)) (column c) d in
 let f:=witnesses c d in
 body (newFirst d) (newLimit d) (Nat.ltb (oldFirst d) (oldLimit d))
   (beginAt cuts) (final cuts) (firstLine f) (pos (finalLine f)) (opaque (firstLine f)) (orb (exposure f) (oldFence f))
   (walk f) (fieldAt f) (code c) (slots c).
Definition requested c p old now (source:Text) i :=
 let obs:=currentAt c i in
 match i with
 | Annotation note=>Hidden (NoteProgram.first note) (NoteProgram.past note)
                           (NoteProgram.payload note) obs
 | Region d=>
   let cuts:=bounds (length source) (length (visible p old)) (column c) d in
   BodyInput (preceding cuts) (next cuts) (missingLeft cuts)
    (rowInput c p old source d)
    (ObjectDelivery.dispatch (otherWriters c) (pure c) (objectFields c))
    (query c p old now d) (alternatives (witnesses c d)) obs
 end.
Definition bindings c p old now v :=
 sites (length (raw v)) (length (visible p old)) (length (CapturedRows.rawBlocks p now))
       0 0 (retained c).
Definition requests c p old now v list_ :=map (requested c p old now (raw v)) list_.
Definition origin c p old now :=
 edited (length (visible p old)) (length (CapturedRows.rawBlocks p now)) (retained c).
Lemma issued c p old now v : origin c p old now ->
 exists list_,bindings c p old now v=Some list_.
Proof. intro O. exact (from_pages _ _ _ _ O). Qed.

Fixpoint sampled ticket c list_ :=
 match list_ with []=>True | i::t=>unchanged ticket (currentAt c i) /\ sampled ticket c t end.
Lemma notes_live c p old now v list_ :
 let req:=requests c p old now v list_ in
 NoteOrder.notes (pendingOf v req)=emitted list_ /\
 (sampled (stamp (store v)) c list_ ->NoteOrder.live (stamp (store v)) (pendingOf v req)).
Proof.
 unfold requests,pendingOf. induction list_ as [|[d|m] t [N L]];[cbn;auto| |].
 - cbn [map requested prepare]. destruct (recover _ _ _ _ _ _).
   split;[exact N|]. intros [H T]. exact (conj H (L T)).
 - destruct m. split;[cbn [map prepare requested NoteOrder.notes emitted NoteProgram.first NoteProgram.past NoteProgram.payload];now f_equal|]. intros [H T]. exact (conj H (L T)).
Qed.
Definition ready cap c p old now v list_ :=
 origin c p old now /\
 NoteOrder.History (raw v) (hidden (retained c)) /\
 SourceCallProgram.hasLegacyFooter (raw v)=false /\
 sampled (stamp (store v)) c list_ /\
 peak (schedule v (requests c p old now v list_))<=cap /\
 unchanged (stamp (store v)) (WriteState.atStart (commitChecks c)) /\
 unchanged (stamp (store v)) (atSwap (commitChecks c)).
Lemma permitted cap c p old now v list_ :
 bindings c p old now v=Some list_ ->ready cap c p old now v list_ ->
 controls cap v (requests c p old now v list_) (commitChecks c).
Proof.
 intros B [_ [H [F [L T]]]]. destruct (notes_live c p old now v list_) as [N K].
 split;[exact F|]. split.
 - rewrite N. rewrite (hidden_sites _ _ _ _ _ _ _
      (annotation_order _ _ _ (NoteOrder.every_note _ _ H)) B). exact H.
 - exact (conj (K L) T).
Qed.

Definition derived c p old now v list_ :=
 let source:=raw v in let snapshot:=viewAt p old now (retained c) (meta c) in
 emitted list_=hidden (retained c) /\
 (forall d,ReceiptSelection.member (Region d) list_ <->
    ReceiptSelection.isGap snapshot (observed (retained c)) 0 0
      (oldFirst d) (oldLimit d) (newFirst d) (newLimit d) /\ necessary d).
Theorem issued_exact c p old now v list_ :
 bindings c p old now v=Some list_ ->
 NoteOrder.History (raw v) (hidden (retained c)) ->
 derived c p old now v list_.
Proof.
 intros B H. split.
 - exact (hidden_sites _ _ _ _ _ _ _ (annotation_order _ _ _ (NoteOrder.every_note _ _ H)) B).
 - exact (visible_sites (length (raw v)) (viewAt p old now (retained c) (meta c))
         (retained c) 0 0 list_ (le_0_n _) (le_0_n _) B).
Qed.

Definition nextVersion ceiling c p old now v list_:=
 advanceVersion ceiling v (rich c) (schedule v (requests c p old now v list_)).
Definition object_positions c p old now v w list_ :=
 forall pre d post,list_=pre++Region d::post ->
 let b:=rowInput c p old (raw v) d in
 ObjectDelivery.eligibleRow (pure c) (objectFields c) b ->
 ObjectDelivery.object_at v (requests c p old now v list_) w (length pre) b
    (pure c) (objectFields c) (query c p old now d) (alternatives (witnesses c d)).
Lemma generated_objects c p old now v w list_ :
 ObjectDelivery.object_receipts v (requests c p old now v list_) w ->
 object_positions c p old now v w list_.
Proof.
 intros H pre d post E b G.
 set (cuts:=bounds (length (raw v)) (length (visible p old)) (column c) d).
 pose proof (H (requests c p old now v pre) (requests c p old now v post)
    (preceding cuts) (next cuts) (missingLeft cuts) b (pure c) (objectFields c)
    (otherWriters c) (query c p old now d) (alternatives (witnesses c d))
    (currentAt c (Region d))) as K.
 cbv zeta in K. unfold requests in K. rewrite ScopeBoundaries.map_length in K.
 apply K;[rewrite E,QtSlices.mapped_join;reflexivity|exact G].
Qed.
Definition finished base capacity ceiling c p old now v w :=
 exists list_,bindings c p old now v=Some list_ /\ derived c p old now v list_ /\
 outcome base capacity ceiling (repair c) (commitChecks c) v
          (requests c p old now v list_) (rich c) w /\
 object_positions c p old now v w list_.
Theorem derived_delivery base capacity ceiling c p old now v list_ :
 validVersion base ceiling capacity v ->
 bindings c p old now v=Some list_ ->ready capacity c p old now v list_ ->
 finished base capacity ceiling c p old now v (nextVersion ceiling c p old now v list_).
Proof.
 intros V B R.
 exists list_. split;[exact B|].
 split;[exact (issued_exact _ _ _ _ _ _ B (proj1 (proj2 R)))|].
 pose proof (permitted _ _ _ _ _ _ _ B R) as P.
 pose proof (recover_version _ _ _ (repair c) _ _ _ (rich c) V P) as K.
 split;[exact K|apply generated_objects;exact (ObjectDelivery.saved_objects _ _ _ _ _ _ _ _ _ P K)].
Qed.
Print Assumptions derived_delivery.
