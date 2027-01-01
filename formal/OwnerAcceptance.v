(* A proposal is read inside its owner's reference context. Block
   equality here uses the native simultaneous fragment traversal. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Operations Rendering StringEditor Native NativeEdit Rank
 Balance Damage Selection Restriction IndexedRows OwnerPath OwnerReplay
 SemanticProgram SemanticChange AuthoredFormat EditedProgram.
Require SemanticProjection ReceiptProgram ReceiptSelection.

Record Observation := observation {
  sourceTable:option OwnerFrame;
  liveRows:list ObservedRow;
  readBack:Text->Contextual*list ObservedRow
}.
Definition accepts pure o wire :=
 let '(b,rs):=readBack o wire in
 replayOwner pure (sourceTable o) (matchesRows (liveRows o) rs) b.

Definition matchesFrame pure (live:option OwnerFrame) parsed :=
 match live,foundGrids parsed with
 | None,[]=>True
 | Some x,[y]=>
     ownerHeight x=ownerHeight y /\ ownerWidth x=ownerWidth y /\ columnKey y=columnKey x /\
     (pure=true \/ layoutKey y=layoutKey x) /\ ownerLeading parsed=1 /\
     ownerTrailing parsed=1 /\ ownerOpening parsed=1 /\ ownerClosing parsed=finalEdge parsed
 | _,_=>False end.

Definition faithful pure o wire :=
 let '(c,rs):=readBack o wire in
 matchesFrame pure (sourceTable o) c /\
 map SemanticProjection.signature (liveRows o)=map SemanticProjection.signature rs /\
 liveRows o<>[] /\ (forall mode,sameAttributes mode (liveRows o) rs).

Lemma frame_gate pure grid same c :
 replayOwner pure grid same c=true <-> matchesFrame pure grid c /\ same=true.
Proof.
 unfold replayOwner,matchesFrame.
 destruct grid as [a|],(foundGrids c) as [|b [|d t]];try solve [intuition discriminate].
 rewrite andb_iff,grid_exact,!equal_iff. reflexivity.
Qed.
Theorem native_replay pure o wire :
 accepts pure o wire=true -> faithful pure o wire.
Proof.
 unfold accepts,faithful. destruct (readBack o wire) as [c rows].
 rewrite frame_gate. intros [G R]. split;[exact G|].
 pose proof (all_attributes _ _ R) as A.
 apply SemanticProjection.native_sound,SemanticProjection.reuse_iff in R. tauto.
Qed.

Lemma verified_iff check wire value :
 verified check wire=Some value <-> wire=value /\ check wire=true.
Proof. unfold verified. destruct (check wire);intuition congruence. Qed.

(* No assumption on the writer, compactor, old export, or choice of
   source interval. Both compact and uncompressed spellings must pass. *)
Theorem fresh_checked src n b inputs check value :
 freshOffer src n b inputs check=Some value -> check value=true.
Proof.
 unfold freshOffer. destruct (ReceiptProgram.replaces b).
 - rewrite verified_iff. intros [<- H]. exact H.
 - destruct (ReceiptProgram.extent b) as [a z].
   assert (K:verified check (writtenOwner inputs)=Some value -> check value=true).
   { rewrite verified_iff. now intros [<- H]. }
   destruct (equal _ _);[exact K|]. destruct (canonical _ _) as [prior|];[|exact K].
   destruct (andb _ _) eqn:R.
   + apply andb_iff in R as [_ H]. intro E. now injection E as <-.
   + clear R. destruct (compactWire _ _ _ _ _) as [x|];[|exact K].
     destruct (andb _ _) eqn:C;[|exact K]. apply andb_iff in C as [_ H].
     intro E. now injection E as <-.
Qed.

Theorem repair_iff check proposal written wire :
 repairedOffer check proposal written=Some wire <->
 (check proposal=true /\ wire=proposal) \/
 (check proposal=false /\ check written=true /\ wire=written).
Proof.
 unfold repairedOffer,OwnerPath.reconcile,OwnerKernel.spelling.
 destruct (check proposal) eqn:P;cbn [andb orb].
 - intuition congruence.
 - destruct (check written);intuition congruence.
Qed.
Theorem rejected_both pure o proposed exported :
 ~faithful pure o proposed -> ~faithful pure o exported ->
 repairedOffer (accepts pure o) proposed exported=None.
Proof.
 intros P E. destruct (repairedOffer _ _ _) eqn:H;[|reflexivity].
 apply repair_iff in H as [[H _]|[_ [H _]]];exfalso;auto using native_replay.
Qed.
Theorem stable_recorded doc rev stable :
 staleRecorded doc rev stable=false <-> doc=false /\ rev=false /\ stable=true.
Proof. destruct doc,rev,stable;cbn;intuition discriminate. Qed.

(* The checked plan has no caller-supplied emit function. An existing
   merged batch is indexed by the same owner, in the same order as the
   partition. A miss on that route never authorizes a rejected batch. *)
Definition Capture := ReceiptProgram.Owner->Observation.
Definition Offers := ReceiptProgram.Owner->ExportInputs.
Definition fresh pure (sample:Capture) src n (inputs:Offers) b :=
 freshOffer src n b (inputs b) (accepts pure (sample b)).
Definition corrected pure (sample:Capture) (proposed:ReceiptProgram.Owner->Text)
                     (inputs:Offers) b :=
 repairedOffer (accepts pure (sample b)) (proposed b) (writtenOwner (inputs b)).
Definition sound pure (sample:Capture) (offer:ReceiptProgram.Owner->option Text) :=
 forall b wire,offer b=Some wire ->faithful pure (sample b) wire.
Theorem fresh_sound pure sample src n inputs :
 sound pure sample (fresh pure sample src n inputs).
Proof.
 intros b w H. apply native_replay. exact (fresh_checked _ _ _ _ _ _ H).
Qed.
Theorem corrected_sound pure sample proposed inputs :
 sound pure sample (corrected pure sample proposed inputs).
Proof.
 intros b w H. apply native_replay. apply repair_iff in H as [[E ->]|[_ [E ->]]];assumption.
Qed.

Definition payload (offer:ReceiptProgram.Owner->option Text) b :=
 match offer b with Some s=>s | None=>[] end.
Theorem all_offered offer bs :
 allOffered offer bs=true <->
 forall b,ReceiptSelection.member b bs -> offer b=Some (payload offer b).
Proof.
 induction bs as [|x xs IH];[cbn;tauto|].
 cbn [allOffered ReceiptSelection.member].
 destruct (offer x) as [w|] eqn:E.
 - rewrite IH. split.
   + intros H b [->|M];[unfold payload;now rewrite E|auto].
   + intros H b M. apply H. now right.
 - split;[discriminate|]. intro H. specialize (H x (or_introl eq_refl)). congruence.
Qed.

Print Assumptions native_replay.
Print Assumptions fresh_sound.
Print Assumptions corrected_sound.
Print Assumptions rejected_both.
