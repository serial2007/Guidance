(* Bind the saved root, actual offers, and surviving pages. A reader
   consumes the full new wire, including unchanged spelling at its seams. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Native NativeEdit Operations Rendering StringEditor
 Selection Restriction Rank Balance Damage Origins IndexedRows Pieces Reload Lifetime
 Outside KeptRuns GrantProgram SourceCall SourceCallProgram WriteState WriteExec
 WriteCommit BlockWriteProgram EditedProgram EditedBlocks ReceiptProgram
 ReceiptSelection ReceiptPublication ReceiptProgress Edges IntermediateSeams
 AdjacentOwners OwnerAcceptance BoundPublication BatchAssembly PublishedRuns.
Require OwnerPath PageSplice SourceSurvival SeamReparse.

Record Version := version { store:Store; pages:list OwnerPath.Run }.
Definition raw v:=content (image (store v)).
Definition validVersion base ceiling capacity v :=
 Lifetime.legal ceiling (stamp (store v)) /\ soundRoot (image (store v)) /\
 length (raw v)<=capacity /\ SourceSurvival.Written base (raw v) (pages v).

Definition projected v bs emit :=
 interpretation (raw v) 0 (outputs emit bs).
Definition advanceVersion ceiling v rich p :=
 version (storeAt (bump ceiling (stamp (store v)))
                  (whole (after p) rich (endingBasis (image (store v)))))
         (advance (pack p) 0 (pages v)).
Definition respects v w p :=
 sameOrigins (pages w) (advance p 0 (pages v)) /\
 (forall i j,relocate p i=Some j -> forall x,
    PageSplice.owns (pages w) j x <-> PageSplice.owns (pages v) i x).

Lemma restore_input old emit bs view :
 makePlan view (length old) true false=Some bs ->
 let p:=interpretation old 0 (outputs emit bs) in before p=old.
Proof.
 intros P p. destruct (ordered _ _ _ emit P) as [O _].
 destruct (freeze_fits old (length (after p)) _ 0 0 O (le_n _)) as [ds [rs [n F]]].
 exact (proj1 (EditedBlocks.local_write _ _ _ _ _ _ _ _ _ F)).
Qed.

Lemma derive_runs base ceiling capacity v bs view emit :
 validVersion base ceiling capacity v ->
 makePlan view (length (raw v)) true false=Some bs ->
 let p:=projected v bs emit in
 peak (pack p)<=capacity ->
 (forall b,member b bs->encodableAt (raw v) emit b) ->
 let next:=advance (pack p) 0 (pages v) in
 length (after p)<=capacity /\
 SourceSurvival.RetainedAfter base (after p) next /\
 sameOrigins next (advance p 0 (pages v)).
Proof.
 intros [_ [_ [Size W]]] P p Peak K next.
 destruct (ordered _ _ _ emit P) as [O _].
 destruct (coordinates _ _ _ _ O K) as [R [C L]].
 pose proof (restore_input _ emit _ _ P) as E. fold p in E,L.
 rewrite <-E in L at 1.
 destruct (raw_obligations capacity p R L C Peak) as [B [A [_ [_ [_ [Y I]]]]]].
 split;[now rewrite <-A|]. split;[|apply packed_origins].
 rewrite <-A. exact (next_root base capacity (pack p) (raw v) (pages v) (eq_trans B E) W Size I).
Qed.

(* No "sound offer" assumption here. The two input forms correspond to
   exportEditedBlock and the complete vector from reconcileWritten. *)
Inductive Route := Export | Reconcile (changes:list OwnerPath.Patch).
Definition offered pure sample v view bs inputs kind :=
 match kind with
 | Export=>Some (fresh pure sample (raw v) (covered view) inputs)
 | Reconcile changes=>
   match OwnerPath.recordedValues (raw v) bs changes with
   | None=>None
   | Some values=>Some (corrected pure sample (proposalAt values) inputs)
   end
 end.
Lemma genuine pure sample v view bs inputs kind offer :
 offered pure sample v view bs inputs kind=Some offer ->sound pure sample offer.
Proof.
 destruct kind as [|ds];cbn [offered].
 - intro H. injection H as <-. apply fresh_sound.
 - destruct (OwnerPath.recordedValues _ _ _) as [ws|];[|discriminate].
   intro H. injection H as <-. apply corrected_sound.
Qed.

Definition snapshotProof pure (sample:Capture) v bs kind (emit:ReceiptPublication.Export) :=
 match kind with
 | Export=>True
 | Reconcile ds=>exists values,
   OwnerPath.recordedValues (raw v) bs ds=Some values /\ withKeys bs (proposalAt values)=values /\
   (forall n dest,spellFrozen (raw v) n (frozenFields ds)=Some dest ->
      dest=after (projected v bs (proposalAt values)) /\ n=Some (length dest)) /\
   ((forall b,member b bs -> accepts pure (sample b) (proposalAt values b)=true) ->
      after (projected v bs emit)=after (projected v bs (proposalAt values)))
 end.
Lemma outputs_same bs (a b:ReceiptPublication.Export) :
 (forall x,member x bs -> a x=b x) -> outputs a bs=outputs b bs.
Proof.
 induction bs as [|x t IH];[reflexivity|]. intro H.
 change ((fst (extent x),snd (extent x),a x)::outputs a t=
         (fst (extent x),snd (extent x),b x)::outputs b t).
 rewrite (H x (or_introl eq_refl)). f_equal. apply IH. intros u M. now apply H;right.
Qed.
Theorem snapshots pure sample v view bs inputs kind offer :
 makePlan view (length (raw v)) true false=Some bs ->
 offered pure sample v view bs inputs kind=Some offer ->
 snapshotProof pure sample v bs kind (payload offer).
Proof.
 intros P. destruct kind as [|ds];[now intros|]. cbn [offered snapshotProof].
 destruct (OwnerPath.recordedValues _ _ _) as [ws|] eqn:D;[|discriminate].
 intro H. injection H as <-. exists ws. split;[reflexivity|].
 split;[exact (proj1 (recombine _ _ _ _ _ P D))|]. split.
 - intros n dest. exact (recorded_exact _ _ _ _ _ _ _ P D).
 - intros All. unfold projected. rewrite (outputs_same bs _ (proposalAt ws));[reflexivity|].
   intros b M. unfold payload,corrected,OwnerPath.repairedOffer. now rewrite (All b M).
Qed.

Record Command := command {
 view:View; live:Capture; exports:Offers; pure:bool; route:Route;
 rich:Text; guards:Readings; correction:WriteState.Reconcile
}.
Definition choose v c bs:=offered (pure c) (live c) v (view c) bs (exports c) (route c).
Definition applyOwners limit capacity ceiling v c emit :=
 writePlan limit capacity ceiling (correction c) (guards c) (stamp (store v)) (image (store v))
   (view c) true false false false true (rich c) emit.
Definition authority limit capacity v c bs offer :=
 let emit:=payload offer in let p:=projected v bs emit in
 makePlan (view c) (length (raw v)) true false=Some bs /\
 choose v c bs=Some offer /\ allOffered offer bs=true /\ hasLegacyFooter (raw v)=false /\
 unchanged (stamp (store v)) (atStart (guards c)) /\
 unchanged (stamp (store v)) (atSwap (guards c)) /\
 length (after p)<=limit /\ peak (pack p)<=capacity /\
 (forall b,member b bs->encodableAt (raw v) emit b).
Definition delivered base limit capacity ceiling v c bs emit w :=
 let p:=projected v bs emit in
 applyOwners limit capacity ceiling v c emit=(true,Some (store w)) /\
 validVersion base ceiling capacity w /\ precedes (stamp (store v)) (stamp (store w)) /\
 effect (pure c) (live c) (raw v) (raw w) (view c) bs emit /\
 respects v w p /\ SourceSurvival.RetainedAfter base (raw w) (pages w) /\
 snapshotProof (pure c) (live c) v bs (route c) emit.
Theorem write_version base limit capacity ceiling v c bs offer :
 validVersion base ceiling capacity v -> authority limit capacity v c bs offer ->
 let emit:=payload offer in let p:=projected v bs emit in
 delivered base limit capacity ceiling v c bs emit (advanceVersion ceiling v (rich c) p).
Proof.
 intros V [P [O [All [N [X [Y [H [Peak K]]]]]]]] emit p.
 destruct (derive_runs _ _ _ _ _ _ emit V P Peak K) as [Fit [U Same]].
 destruct V as [J [D [A W]]].
 pose proof (genuine _ _ _ _ _ _ _ _ O) as S.
 destruct (checked_publication limit capacity ceiling (correction c) (guards c)
    (stamp (store v)) (image (store v)) (view c) (rich c) bs (pure c) (live c) offer
    P S All D N X Y H A Peak K) as [Commit [Root Eff]].
 split;[exact Commit|]. split.
 - split;[now apply bounded_counter|]. split;[exact Root|]. split;[exact Fit|exact (proj1 U)].
 - split;[apply advances|]. split;[exact Eff|]. split.
   + split;[exact Same|]. intros i j R x. unfold advanceVersion. cbn [pages].
     change (PageSplice.owns (advance (pack p) 0 (pages v)) j x <-> PageSplice.owns (pages v) i x).
     rewrite (packed_origins p 0 (pages v) j x). exact (shifted_units _ _ _ R 0 (pages v) x).
   + split;[exact U|]. exact (snapshots _ _ _ _ _ _ _ _ P O).
Qed.
Print Assumptions write_version.
