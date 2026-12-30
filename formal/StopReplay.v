(* A temporary paragraph belongs to a presentation, not to the source.
   Its exact position is part of the coordinate system of an inverse.
   No equality of text or approximation by block count occurs here. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Native NativeEdit Operations Rendering StringEditor
 Transfer BlockExitProgram BlockExit AuthoringProgram.

Lemma same_position a b : sameStop a b=true <-> a=b.
Proof.
 destruct a as [a|],b as [b|];cbn [sameStop];try (split;congruence).
 split;[intro H;now apply eqb_true in H;subst|intro H;injection H as H;subst;apply self_equal].
Qed.
Lemma aligned a : sameStop a a=true.
Proof. apply same_position;reflexivity. Qed.

(* Removal and insertion may each fail independently. The final read
   after the callback, not the intended position, authorizes replay. *)
Theorem preflight_safe current target release read attach resulting :
 reconcileStop current target release read attach=(true,resulting) ->
 resulting=target.
Proof.
 unfold reconcileStop. destruct (sameStop _ _) eqn:E.
 - intro H. injection H as H. apply same_position in E. congruence.
 - destruct (match current with None=>None | Some i=>release i end);[discriminate|].
   destruct target as [n|];[|intro H;now injection H].
   destruct (read n) as [[valid atEnd] code]. destruct (orb _ _);[discriminate|].
   intro H. injection H as K D. apply same_position in K. congruence.
Qed.
Theorem preflight_ready current target release read attach :
 (forall i, current=Some i -> release i=None) ->
 (forall i, target=Some i -> read i=(true,true,true) /\ attach i=Some i) ->
 reconcileStop current target release read attach=(true,target).
Proof.
 intros R A. unfold reconcileStop. cbv zeta. destruct (sameStop _ _) eqn:E.
 - apply same_position in E. now subst.
 - destruct current as [i|];[cbn beta iota;rewrite (R i eq_refl)|];
   destruct target as [n|];try reflexivity;
   destruct (A n eq_refl) as [P Q];rewrite P,Q;cbn [orb negb];rewrite aligned; reflexivity.
Qed.
Lemma flip_twice pair : invertStops (invertStops pair)=pair.
Proof. now destruct pair. Qed.

Definition cross current (src dst:list Stops) :=
 nativeTransfer false src dst (transferStop current).
Theorem cannot_cross_wrong_rows current pair src dst :
 current<>requireSide pair -> cross current (pair::src) dst=None.
Proof.
 intro N. unfold cross,nativeTransfer,transferStop. destruct (sameStop _ _) eqn:E.
 - apply same_position in E;contradiction.
 - reflexivity.
Qed.
Theorem both_directions pair src dst :
 cross (requireSide pair) (pair::src) dst=
    Some (restoreSide pair,src,invertStops pair::dst) /\
 cross (restoreSide pair) (invertStops pair::dst) src=
    Some (requireSide pair,dst,pair::src).
Proof.
 unfold cross,nativeTransfer,transferStop. cbn [historyStep].
 rewrite aligned,flip_twice. cbn [invertStops requireSide restoreSide]. now rewrite aligned.
Qed.

(* Even an arbitrary stack suffix and a second neighboring fence cannot
   change what is pushed on the return stack. *)
Theorem first_after_projection at_ earlier later :
 let '(span,post):=captureStop (remember at_ true) in
 cross post (span::earlier) later=Some (Some at_,earlier,invertStops span::later) /\
 cross None (invertStops span::later) earlier=None /\
 cross (Some at_) (invertStops span::later) earlier=Some (None,later,span::earlier).
Proof. cbn [captureStop remember]. split;[reflexivity|]. split;[reflexivity|].
 exact (proj2 (both_directions (stops None (Some at_)) earlier later)). Qed.

(* The local row splice is the part that changes block ranks. The
   release must precede application of an older row interval. Leaving
   the stop in place could copy the next row into the restored span. *)
Theorem release_then_restore h (left afterEdit prior right:Text) anchor pos flag :
 let prefix:=left++afterEdit in
 let edge:=length prefix in
 let source:=display h (prefix++right) anchor pos flag in
 let shown:=codeStop source edge RuleRow in
 removeStop shown edge=prefix++right /\
 splice (removeStop shown edge) (length left) (length afterEdit) prior=left++prior++right /\
 splice (left++prior++right) (length left) (length prior) afterEdit=prefix++right.
Proof.
 intros prefix edge source shown.
 assert (H:removeStop shown edge=prefix++right).
 { unfold removeStop,shown,codeStop,source,reveal,edge.
   cbn [createStop TypingProgram.needsStop visibleUnits].
   rewrite empty_owner. exact (write_exact prefix [LF] right []). }
 rewrite H. unfold prefix. rewrite <-app_assoc,!write_exact. auto.
Qed.
Print Assumptions preflight_safe.
Print Assumptions preflight_ready.
Print Assumptions cannot_cross_wrong_rows.
Print Assumptions both_directions.
Print Assumptions first_after_projection.
Print Assumptions release_then_restore.

Require Import HistoryEntryProgram.

Theorem reject_before_transfer after redo ok :
 pageAttempt true false after redo ok=[BeforeUndoRedo].
Proof. reflexivity. Qed.
Theorem entry_ready current pair tail busy resize :
 checkedGate busy resize (pair::tail) (Some false)
   (sameStop current (requireSide pair))=Ready <->
 busy=false /\ resize=false /\ current=requireSide pair.
Proof.
 unfold checkedGate. destruct busy,resize;cbn [stackEmpty orb];try (intuition discriminate).
 destruct (sameStop _ _) eqn:E.
 - apply same_position in E. intuition.
 - split;[discriminate|]. intros [_ [_ K]]. rewrite K,aligned in E. discriminate.
Qed.

(* The calls surrounding a fragment transfer are not allowed to supply
   an arbitrary replacement. Align the physical stop first, recheck its
   position with the native gate, and only then move a single command. *)
Definition projectedStep current src dst release read attach busy resize :=
 match src with
 | []=>None
 | head::rest=>
    let '(ok,actual):=reconcileStop current (requireSide head) release read attach in
    if ok then
      match checkedGate busy resize src (Some false) (sameStop actual (requireSide head)) with
      | Ready=>cross actual src dst
      | _=>None end
    else None
 end.
Theorem projected_step_exact current pair rest dst release read attach busy resize :
 projectedStep current (pair::rest) dst release read attach busy resize=
 let '(ok,_):=reconcileStop current (requireSide pair) release read attach in
 if andb ok (negb (orb busy resize)) then
   Some (restoreSide pair,rest,invertStops pair::dst)
 else None.
Proof.
 unfold projectedStep. destruct (reconcileStop _ _ _ _ _) as [[|] actual] eqn:R;[|reflexivity].
 pose proof (preflight_safe _ _ _ _ _ _ R) as A. rewrite A,aligned.
 destruct busy,resize;try reflexivity. exact (proj1 (both_directions pair rest dst)).
Qed.

(* The double traversal reverses exactly the executed prefix. Failed
   transitions return no new endpoint; callers retain the original pair
   of stacks. Physical gaps between consecutive commands need not match. *)
Definition canAlign (release:nat->StopPosition) (read:nat->bool*bool*bool) (attach:nat->StopPosition) :=
 (forall p,release p=None) /\
 (forall p,read p=(true,true,true) /\ attach p=Some p).
Definition Stopped := (StopPosition*list Stops*list Stops)%type.
Fixpoint forwardSteps n (state:Stopped) release read attach : option Stopped :=
 match n with
 | 0=>Some state
 | S k=>let '(live,src,dst):=state in
    match projectedStep live src dst release read attach false false with
    | None=>None
    | Some next=>forwardSteps k next release read attach end
 end.
Fixpoint accumulate (src dst:list Stops) :=
 match src with []=>dst | h::t=>accumulate t (invertStops h::dst) end.
Theorem replay_many release read attach :
 canAlign release read attach -> forall prefix rest dst live,
 exists final,
 forwardSteps (length prefix) (live,prefix++rest,dst) release read attach=
 Some (final,rest,accumulate prefix dst).
Proof.
 intros [R A] prefix. induction prefix as [|head tail IH];intros rest dst live.
 - now exists live.
 - cbn [length app forwardSteps]. rewrite projected_step_exact.
   rewrite preflight_ready;[|auto|auto]. apply IH.
Qed.
Lemma reverse_stack xs ys :
 accumulate (accumulate xs ys) [] = accumulate ys [] ++ xs.
Proof.
 revert ys. induction xs as [|x t IH];intro ys.
 - cbn [accumulate]. generalize (accumulate ys []). induction l;cbn;congruence.
 - cbn [accumulate]. rewrite IH. cbn [accumulate].
   rewrite flip_twice. clear IH. revert ys x t.
   assert (Q:forall (zs a b:list Stops),accumulate zs (a++b)=accumulate zs a++b).
   { induction zs;cbn [accumulate];intros;[reflexivity|exact (IHzs (invertStops a::a0) b)]. }
   intros. pose proof (Q ys [] [x]) as P. cbn [app] in P. rewrite P,<-app_assoc. reflexivity.
Qed.
Print Assumptions entry_ready.
Print Assumptions projected_step_exact.
Print Assumptions replay_many.

Lemma accumulate_app xs ys zs :
 accumulate xs (ys++zs) = accumulate xs ys++zs.
Proof.
 revert ys. induction xs as [|h t IH];intro ys;[reflexivity|].
 exact (IH (invertStops h::ys)).
Qed.
Lemma accumulate_size xs ys :
 length (accumulate xs ys)=length xs+length ys.
Proof.
 revert ys. induction xs as [|h t IH];intro ys;[reflexivity|].
 cbn [accumulate length]. rewrite IH. cbn [length]. now rewrite <-plus_n_Sm.
Qed.
Theorem undo_redo_stacks release read attach prefix rest dst live :
 canAlign release read attach ->
 exists mid final,
 forwardSteps (length prefix) (live,prefix++rest,dst) release read attach=
   Some (mid,rest,accumulate prefix dst) /\
 forwardSteps (length prefix) (mid,accumulate prefix dst,rest) release read attach=
   Some (final,dst,prefix++rest).
Proof.
 intro A. destruct (replay_many _ _ _ A prefix rest dst live) as [mid M].
 destruct (replay_many _ _ _ A (accumulate prefix []) dst rest mid) as [final F].
 exists mid,final. split;[exact M|].
 pose proof (accumulate_app prefix [] dst) as J.
 pose proof (accumulate_app (accumulate prefix []) [] rest) as K.
 rewrite reverse_stack in K. cbn [accumulate app] in J,K.
 rewrite accumulate_size in F. cbn [length] in F.
 now rewrite <-plus_n_O,<-J,K in F.
Qed.
Print Assumptions undo_redo_stacks.

(* Safety for partial hosts. No assumption about ANY callback, even if
   it reports success for a wrong edge. A successful traversal determines
   both stack endpoints. Forward and reverse can use different hosts. *)
Lemma consumed_prefix release read attach prefix :
 forall rest dst live result,
 forwardSteps (length prefix) (live,prefix++rest,dst) release read attach=Some result ->
 exists final,result=(final,rest,accumulate prefix dst).
Proof.
 induction prefix as [|h t IH];intros rest dst live result H.
 - cbn [length forwardSteps app] in H. injection H as H. now exists live.
 - cbn [length forwardSteps app] in H. rewrite projected_step_exact in H.
   destruct (reconcileStop _ _ _ _ _) as [[|] obs] in H;[|discriminate].
   exact (IH _ _ _ _ H).
Qed.

Theorem arbitrary_callbacks release read attach release' read' attach'
         prefix rest dst live middle moved remaining result :
 forwardSteps (length prefix) (live,prefix++rest,dst) release read attach=
   Some (middle,remaining,moved) ->
 forwardSteps (length prefix) (middle,moved,remaining) release' read' attach'=
   Some result ->
 exists final,result=(final,dst,prefix++rest).
Proof.
 intros A B. destruct (consumed_prefix _ _ _ prefix _ _ _ _ A) as [mid E].
 injection E as _ R M. subst remaining moved.
 pose proof (accumulate_app prefix [] dst) as J. cbn [app] in J.
 rewrite J in B.
 assert (K:length (accumulate prefix [])=length prefix)
   by (rewrite accumulate_size;cbn [length];now rewrite <-plus_n_O).
 rewrite <-K in B.
 destruct (consumed_prefix _ _ _ (accumulate prefix []) _ _ _ _ B) as [final X].
 exists final. pose proof (accumulate_app (accumulate prefix []) [] rest) as U.
 rewrite reverse_stack in U. cbn [app accumulate] in U. now rewrite U in X.
Qed.
Print Assumptions arbitrary_callbacks.
