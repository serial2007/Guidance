(* Observable result of the serialized endpoint callback. A shared
   baseline can reverse a draft without publishing. Equal values do not
   bump a ticket. A failed publication retains the live version at the
   failing check and re-arms the dirty flag. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender NativeEdit IndexedRows Pieces Reload Lifetime Damage
 WriteState WriteExec WriteCommit AuthoringProgram FragmentState FragmentProgram
 FragmentRange FragmentReplay.

Definition agreesWith host target :=
 Pieces.content (image host)=Pieces.content target /\ Pieces.cache (image host)=Pieces.cache target.
Lemma unit_equal a b : equalUnits a b=true <-> a=b.
Proof. unfold equalUnits. destruct (sameText a b);intuition congruence. Qed.
Lemma value_iff host target : sameValue host target=true <-> agreesWith host target.
Proof.
 unfold sameValue,agreesWith. split.
 - intro E. apply andb_iff in E as [X Y]. apply unit_equal in X,Y. split;now symmetry.
 - intros [A B]. apply andb_iff. split;apply unit_equal;now symmetry.
Qed.
Lemma empty_cache (xs:Text) : Nat.eqb (length xs) 0=true -> xs=[].
Proof. destruct xs;[reflexivity|discriminate]. Qed.
Theorem reverse_is_equal h host target :
 consistentBuffers h host target -> reverseOnly h host target=true ->
 sameValue host target=true.
Proof.
 intros B H. unfold reverseOnly in H.
 apply andb_iff in H as [H L]. apply andb_iff in H as [H R].
 apply andb_iff in H as [_ I]. apply empty_cache in L,R.
 apply value_iff. split;[symmetry;apply B,I|congruence].
Qed.

Definition callbackSpec cap readings host h target :=
 if dormant h then outcome (Some host) (needsWrite h) Silent else
 if sameValue host target then outcome (Some host) false (onRevert h) else
 let ticket:=stamp host in
 let ready:=liveAt (touch ticket (image host)) in
 if ready (atStart readings) then
   if ready (atSwap readings) then
     outcome (snd (installVersion cap host target)) false (onEdit h)
   else outcome (atSwap readings) true Silent
 else outcome (atStart readings) true Silent.

Theorem callback_exact cap repair readings host h target :
 consistentBuffers h host target ->
 onRestored cap repair readings host h target=callbackSpec cap readings host h target.
Proof.
 intro B. unfold onRestored,callbackSpec.
 destruct (dormant h);[reflexivity|].
 destruct (reverseOnly _ _ _) eqn:R.
 - now rewrite (reverse_is_equal _ _ _ B R).
 - destruct (sameValue _ _);[reflexivity|]. rewrite restore_exact.
   cbv zeta. destruct (liveAt _ (atStart readings));[|reflexivity].
   now destruct (liveAt _ (atSwap readings)).
Qed.

Lemma fresh_iff host d :
 liveAt (touch (stamp host) (image host)) d=true <-> unchanged (stamp host) d.
Proof.
 destruct d as [s|];[|cbn;intuition discriminate].
 cbn [unchanged liveAt touch issued].
 destruct (SourceCall.equalTicket _ _);intuition congruence.
Qed.
Theorem dirty_iff cap repair readings host h target :
 consistentBuffers h host target -> dormant h=false ->
 dirty (onRestored cap repair readings host h target)=true <->
 ~agreesWith host target /\
 ~(unchanged (stamp host) (atStart readings) /\ unchanged (stamp host) (atSwap readings)).
Proof.
 intros B E. rewrite callback_exact by exact B.
 unfold callbackSpec. rewrite E. cbv zeta.
 pose proof (value_iff host target) as U.
 pose proof (fresh_iff host (atStart readings)) as X.
 pose proof (fresh_iff host (atSwap readings)) as Y.
 destruct (sameValue _ _), (liveAt _ (atStart readings)), (liveAt _ (atSwap readings));
 cbn [dirty];intuition discriminate.
Qed.

Definition installedCorrectly host target result :=
 dirty result=false /\ exists now,
 live result=Some now /\ agreesWith now target /\
 soundRoot (image now) /\ endingBasis (image now)=endingBasis (image host) /\
 (now=host \/ precedes (stamp host) (stamp now)).
Theorem active_correct cap repair readings host h target :
 consistentBuffers h host target -> dormant h=false ->
 soundRoot (image host) -> soundRoot target ->
 unchanged (stamp host) (atStart readings) -> unchanged (stamp host) (atSwap readings) ->
 installedCorrectly host target (onRestored cap repair readings host h target).
Proof.
 intros B D P T X Y. rewrite callback_exact by exact B.
 unfold callbackSpec,installedCorrectly. rewrite D.
 destruct (sameValue _ _) eqn:S.
 - split;[reflexivity|]. exists host. split;[reflexivity|].
   split;[apply value_iff,S|]. auto.
 - cbv zeta. rewrite (proj2 (fresh_iff _ _) X),(proj2 (fresh_iff _ _) Y).
   split;[reflexivity|]. unfold installVersion,replaceRoot.
   cbn [snd live]. eexists. split;[reflexivity|].
   split;[now split|]. split;[exact T|]. split;[reflexivity|]. right. apply advances.
Qed.

(* One transition at the native transfer boundary. Its source argument
   is read from the restored entry, never obtained by exporting the live
   document. The application's notification may subsequently reenter. *)
Definition replayAndNotify cap repair readings host h v src dst :=
 match step v src dst with
 | None=>None
 | Some (next,rest,moved)=>
   Some (next,rest,moved,onRestored cap repair readings host h (source next))
 end.
Theorem saved_fragment_commit cap repair readings host h pre first tail liveBlock rest post
                              a p x y pair target identity index src dst :
 consistentBuffers h host target -> dormant h=false ->
 soundRoot (image host) -> soundRoot target ->
 unchanged (stamp host) (atStart readings) -> unchanged (stamp host) (atSwap readings) ->
 let v:=shown (pre++liveBlock::rest++post) (requireSide pair) (image host) index x y in
 let command:=endpoint pre first tail rest a p pair target identity in
 exists out,
 replayAndNotify cap repair readings host h v (command::src) dst=
   Some (installed pre first tail post a p (restoreSide pair) target identity,src,
    endpoint pre liveBlock rest tail x y (invertStops pair) (image host) index::dst,out) /\
 installedCorrectly host target out.
Proof.
 intros B D P T X Y v command. unfold replayAndNotify,v,command. rewrite restore_step.
 eexists. split;[reflexivity|]. apply active_correct;assumption.
Qed.
Print Assumptions callback_exact.
Print Assumptions dirty_iff.
Print Assumptions active_correct.
Print Assumptions saved_fragment_commit.
