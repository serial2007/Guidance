(* At every position of an ordinary notification history, recover the
   actual previous mirror from the earlier signals. The caller cannot
   independently choose a matching previous document for each callback. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations StringEditor QtSliceProgram QtSlices
  QtNotification QtCalls SignalRecovery.
Set Implicit Arguments.

Definition lower (g:Grant) := match g with Some (x,_)=>Some x | None=>None end.
Definition upper (g:Grant) := match g with Some (_,y)=>Some y | None=>None end.

Lemma truthful_at paragraph prefix e rest : forall before,
 truthful paragraph before (prefix++e::rest) ->
 truthful paragraph before prefix /\
 reports (observedEnd paragraph before prefix) (wholeRead paragraph (blocks e))
    (start e) (removed e) (added e) /\
 truthful paragraph (wholeRead paragraph (blocks e)) rest.
Proof.
 induction prefix as [|x prefix IH];intros before H.
 - cbn [app truthful observedEnd] in *. auto.
 - cbn [app truthful observedEnd] in *. destruct H as [First More].
   destruct (IH _ More) as [P T]. auto.
Qed.

Lemma run_split paragraph limit prefix : forall before rest,
 run paragraph limit before (prefix++rest)=
 match run paragraph limit before prefix with
 | Some current=>run paragraph limit current rest | None=>None end.
Proof.
 induction prefix as [|e prefix IH];intros;[reflexivity|].
 cbn [app run]. destruct (ordinary _ _ _ _ _ _ _);[apply IH|reflexivity].
Qed.

Theorem ordinary_value limit old fresh grant pos n k :
 reports old fresh pos n k ->
 forall result,ordinary limit old fresh grant pos n k=Some result -> result=fresh.
Proof.
 intros R result H.
 unfold ordinary in H.
 destruct (Native.nativeExtent _ _ _ _ _) as [[taken put]|] eqn:E;[|discriminate].
 eapply successful_linear;[exact (NotificationFrame.actual_bounds _ _ _ _ _ E)|exact (R _ _ E)|exact H].
Qed.

Theorem at_every_callback paragraph limit before events :
 truthful paragraph before events ->
 (forall result,run paragraph limit before events=Some result ->
                 result=observedEnd paragraph before events) /\
 forall prefix e rest,events=prefix++e::rest ->
 let fresh:=wholeRead paragraph (blocks e) in
 let previous:=observedEnd paragraph before prefix in
 (forall current,run paragraph limit before prefix=Some current ->
   current=previous /\
   (forall result,ordinary limit current fresh (extent e) (start e) (removed e) (added e)=Some result ->
      result=fresh /\ run paragraph limit before events=run paragraph limit result rest)) /\
 (forall old refs prose observed root dest epoch editing offer isolated live groups ws base runs reader encode,
   classified paragraph (blocks e) previous old refs prose observed limit
      (lower (extent e)) (upper (extent e)) (start e) (removed e) (added e)
      root dest epoch editing offer isolated live groups ws base runs reader encode).
Proof.
 intro H. split;[intros;now apply (@every_prefix paragraph limit events)|].
 intros prefix e rest E fresh previous. subst events.
 destruct (@truthful_at paragraph prefix e rest before H) as [P [R T]].
 split.
 - intros current C. pose proof (@every_prefix paragraph limit prefix before current P C) as D.
   split;[exact D|].
   intros result G. rewrite run_split,C. cbn [run]. fold fresh. rewrite G. split;[|reflexivity].
   subst current. eapply ordinary_value;[exact R|exact G].
 - intros. apply signal_to_reopen. exact R.
Qed.
Print Assumptions at_every_callback.

(* Connect the successful ABI call to the same prefix, rather than
   treating the caller's next mirror as a new arbitrary document.
   The handle reads are the remaining environment obligations. *)
Theorem typed_history paragraph limit before prefix e rest
  bindings bases capturing prior self base liveReader oldReader extra current :
  let events:=prefix++e::rest in
  let fresh:=wholeRead paragraph (blocks e) in
  let args:UnifiedEdit.Args NativeEntries.F_SourceEdit_InputRange_recordNotification:=
    (self,(base,(Offset (length fresh),(Offset (start e),(Offset (removed e),
      (Offset (added e),(liveReader,(oldReader,(extra,tt))))))))) in
  truthful paragraph before events ->
  run paragraph limit before prefix=Some current ->
  bindings self=Some (extent e) -> bases base=Some current ->
  capturing liveReader=Some (blocks e) -> prior oldReader=Some current ->
  (forall result,qtNotice paragraph limit bindings bases capturing prior args=Some result ->
   result=fresh /\ run paragraph limit before events=run paragraph limit result rest) /\
  forall old refs prose observed root dest epoch editing offer isolated live groups ws at_ runs reader encode,
    classified paragraph (blocks e) current old refs prose observed limit
      (lower (extent e)) (upper (extent e)) (start e) (removed e) (added e)
      root dest epoch editing offer isolated live groups ws at_ runs reader encode.
Proof.
  intros events fresh args T C G O B R.
  destruct (@at_every_callback paragraph limit before events T) as [_ Steps].
  destruct (Steps prefix e rest eq_refl) as [Previous Contract].
  destruct (Previous current C) as [Known Step].
  split.
  - intros result H. apply Step.
    unfold qtNotice,args in H. rewrite G,O,B,R in H. exact H.
  - rewrite Known. exact Contract.
Qed.
Print Assumptions typed_history.
