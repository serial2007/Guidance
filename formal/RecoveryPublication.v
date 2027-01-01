(* In the recovery branch the old spelling is a proposal only. The raw
   write is chosen at the same pre-bound owner whose current Qt blocks
   were compared. The Qt decoder / encoder pair is kept explicit: a
   successful transaction alone does not prove their equivalence. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Native NativeEdit Operations Rendering StringEditor
 Selection Restriction Rank Balance Damage Origins IndexedRows Pieces Reload
 Lifetime Outside KeptRuns GrantProgram SourceCall SourceCallProgram WriteState
 WriteExec WriteCommit WriteStage BlockWriteProgram EditedProgram EditedBlocks
 BlockCommit ReceiptProgram ReceiptSelection ReceiptPublication ReceiptProgress
 OwnerKernel OwnerPath OwnerReplay RecoveryPath RecoveryTotal UnifiedPairing
 FrozenPairing FencedCommand.

Record Context := context {
  observed:Owner->list Block;
  tentative:Owner->string;
  readBack:Owner->string->list Block;
  eligible:Owner->bool;
  render:Owner->list Block->string
}.
Definition replay ctx o :=
  andb (eligible ctx o) (sameOwner (observed ctx o) (readBack ctx o (tentative ctx o))).
Definition actual ctx o := render ctx o (observed ctx o).
Definition checkSlot ctx o :=
  slot (units (tentative ctx o)) (units (actual ctx o)) (replay ctx o).
Definition emit ctx o :=
  OwnerPath.reconcile (replay ctx o) (units (tentative ctx o)) (units (actual ctx o)).

Theorem owners_emit ctx bs :
  snd (OwnerPath.repair (map (checkSlot ctx) bs))=map (emit ctx) bs.
Proof.
  rewrite repaired_values. induction bs;[reflexivity|].
  cbn [map]. now rewrite IHbs.
Qed.

Theorem owner_semantics ctx o :
  (eligible ctx o=true /\
   observed ctx o=readBack ctx o (tentative ctx o) /\
   observed ctx o<>[] /\ emit ctx o=units (tentative ctx o)) \/
  (replay ctx o=false /\ emit ctx o=units (actual ctx o)).
Proof.
  unfold emit. destruct (replay ctx o) eqn:E.
  - left. unfold replay in E. apply andb_iff in E as [P H].
    apply same_owner_iff in H as [A N]. repeat split;assumption.
  - right. split;reflexivity.
Qed.

(* Precisely characterize the residual encoder obligation. The
   rejected candidate may be arbitrary. No inverse is assumed. *)
Theorem residual ctx o :
  readBack ctx o (asString (emit ctx o))=observed ctx o <->
  (replay ctx o=false -> readBack ctx o (actual ctx o)=observed ctx o).
Proof.
  unfold emit. destruct (replay ctx o) eqn:E.
  - assert (K:readBack ctx o (tentative ctx o)=observed ctx o).
    { unfold replay in E. apply andb_iff in E as [_ Q]. apply same_owner_iff in Q. symmetry;tauto. }
    change (readBack ctx o (asString (units (tentative ctx o)))=observed ctx o <-> (true=false -> readBack ctx o (actual ctx o)=observed ctx o)).
    rewrite exact_string. intuition congruence.
  - change (readBack ctx o (asString (units (actual ctx o)))=observed ctx o <-> (false=false -> readBack ctx o (actual ctx o)=observed ctx o)).
    rewrite exact_string. intuition congruence.
Qed.

Lemma sub_encodable (s:string) i :
  encodable (firstn i (units s)) /\ encodable (skipn i (units s)).
Proof.
  unfold encodable. revert i. induction s as [|u s IH];intros [|i];try solve [split;reflexivity].
  - split;[reflexivity|]. cbn [skipn]. now rewrite exact_string.
  - change (unit (decodeUnit (unit u))::units (asString (firstn i (units s)))=
      unit u::firstn i (units s) /\ units (asString (skipn i (units s)))=skipn i (units s)).
    destruct (IH i) as [L R]. now rewrite roundtrip_unit,L.
Qed.
Lemma encoded_selection s i n : encodable (selected (units s) i n).
Proof.
  unfold selected. pose proof (proj2 (sub_encodable s i)) as K.
  pose proof (proj1 (sub_encodable (asString (skipn i (units s))) n)) as P.
  unfold encodable in K. now rewrite K in P.
Qed.
Lemma encoded_owner ctx bs s : forall cursor,
  encodable (after (interpretation (units s) cursor (outputs (emit ctx) bs))).
Proof.
  induction bs as [|h bs IH];intro cursor.
  - apply sub_encodable.
  - cbn [outputs map interpretation after]. apply joined_bytes;[apply encoded_selection|].
    apply joined_bytes;[|apply IH].
    destruct (owner_semantics ctx h) as [[_ [_ [_ E]]]|[_ E]];rewrite E;unfold encodable;now rewrite exact_string.
Qed.

(* Compose positive progress with the actual receipt walk, private piece
   transaction, pointwise protection and the next document grammar. *)
Theorem recovered_publication limit capacity cap repair r ticket d v rich ctx bs old previous cfg :
  content d=units old ->
  makePlan v (length (content d)) true false=Some bs ->
  let p:=interpretation (content d) 0 (outputs (emit ctx) bs) in
  soundRoot d -> hasLegacyFooter (content d)=false ->
  unchanged ticket (atStart r) -> unchanged ticket (atSwap r) ->
  length (after p)<=limit ->
  separated true p -> NativeEdit.legal (content d) 0 p ->
  length (content d)<=capacity -> length (after p)<=capacity -> privateReady capacity [] p ->
  let next:=asString (after p) in
  writePlan limit capacity cap repair r ticket d v true false false false true rich (emit ctx)=
    replaceRoot cap ticket (WriteState.whole (units next) rich (endingBasis d)) /\
  snd (OwnerPath.repair (map (checkSlot ctx) bs))=map (emit ctx) bs /\
  (forall b, member b bs -> origin v (retained v) 0 0 b /\
    (readBack ctx b (asString (emit ctx b))=observed ctx b <->
      (replay ctx b=false -> readBack ctx b (actual ctx b)=observed ctx b))) /\
  (forall i, i<length (content d) -> protectedUnit v i ->
    exists j, relocate p i=Some j /\ j<length (units next) /\ get (units next) j=get (content d) i) /\
  freshlyPaired previous cfg old next.
Proof.
  intros Old Plan p Root Footer Start Swap Fits Distinct Legal A B K next.
  pose proof (admitted_edit limit capacity cap repair r ticket d v rich (emit ctx) bs
      Plan Root Footer Start Swap Fits Distinct Legal A B K) as Success.
  fold p in Success.
  assert (E:units next=after p).
  { unfold next,p. rewrite Old. apply encoded_owner. }
  destruct (publication limit capacity cap repair r ticket d v true false false false true rich (emit ctx)
      _ Root Footer Success) as [other [Q [_ [_ [_ [_ [_ [_ Outside]]]]]]]].
  rewrite Plan in Q. injection Q as Q. subst other. fold p in Outside.
  rewrite E. split;[exact Success|]. split;[apply owners_emit|].
  split.
  - intros b M. split;[|apply residual].
    destruct (plan_provenance _ _ _ _ _ Plan) as [_ [_ [_ [_ Origin]]]]. now apply Origin.
  - split;[exact Outside|apply reparse_document].
Qed.
Print Assumptions recovered_publication.
Print Assumptions residual.
