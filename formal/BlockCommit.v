(* Compose the local loop, the actual RangeBuilder, the proposal stage and
   both publication guards. The ordinary owner path excludes old positional
   metadata; the wider repair case has a separate model in OwnerRewrite. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Native NativeEdit Pieces Reload Lifetime Outside
 SourceCall SourceCallProgram WriteState WriteExec WriteCommit WriteStage
 EditedProgram EditedBlocks.

Lemma no_footer old result xs :
 hasLegacyFooter old=false -> reconcileRequired old result xs=false.
Proof.
 intro H. unfold reconcileRequired. rewrite H.
 destruct (andb _ _);[reflexivity|]. now destruct (negb _).
Qed.

Theorem direct_swap cap repair r ticket d b rich :
 hasLegacyFooter (content d)=false -> agrees b ->
 let tx:=sealed ticket d b in
 doCommit cap repair r tx rich=
 if liveAt tx (atStart r) then
   if liveAt tx (atSwap r) then
     replaceRoot cap ticket (whole (output b) rich (endingBasis d))
   else refuse (atSwap r)
 else refuse (atStart r).
Proof.
 intros N A tx. unfold doCommit. rewrite current_spec.
 destruct (liveAt tx (atStart r));[|reflexivity].
 unfold doAssemble. unfold tx. cbn [sealed valid staged basis orb andb negb].
 rewrite sealed_ready. rewrite no_footer by exact N.
 cbn [andb sealed valid staged applied privateTree]. rewrite publish_exact;[now destruct (liveAt _ _)|exact A].
Qed.

Definition writeOwners limit capacity cap repair r ticket d bs doc rev stable gs raw diff rich :=
 let old:=content d in
 match freezeLoop limit (length old) 0 0 doc rev stable bs with
 | None=>refuse (atStart r)
 | Some (ds,rs,total)=>
    match spellFrozen old (Some total) ds with
    | None=>refuse (atStart r)
    | Some t=>
       match doStage capacity (touch ticket d) false total gs raw diff t with
       | None=>refuse (atStart r)
       | Some b=>doCommit cap repair r (sealed ticket d b) rich
       end
    end
 end.

Theorem committed_owner limit capacity cap repair r ticket d bs doc rev stable gs raw diff rich dest :
 soundRoot d -> hasLegacyFooter (content d)=false ->
 writeOwners limit capacity cap repair r ticket d bs doc rev stable gs raw diff rich=(true,dest) ->
 let p:=interpretation (content d) 0 bs in
 doc=false /\ rev=false /\ stable=true /\
 unchanged ticket (atStart r) /\ unchanged ticket (atSwap r) /\
 dest=Some (storeAt (bump cap ticket) (whole (after p) rich (endingBasis d))) /\
 (forall i, i<length (content d) -> outside (permitsBlock bs) i ->
   exists j, relocate p i=Some j /\ j<length (after p) /\ get (after p) j=get (content d) i).
Proof.
 intros D N. unfold writeOwners. cbv zeta.
 destruct (freezeLoop _ _ _ _ _ _ _ _) as [[[ds rs] total]|] eqn:F;[|discriminate].
 destruct (spellFrozen _ _ _) as [t|] eqn:S;[|discriminate].
 destruct (doStage _ _ _ _ _ _ _ _) as [b|] eqn:B;[|discriminate].
 destruct (stage_exact capacity (touch ticket d) false total gs raw diff t b D B) as [_ [_ [O T]]].
 rewrite direct_swap;[|exact N|unfold agrees;congruence].
 destruct (liveAt _ (atStart r)) eqn:X;[|discriminate].
 destruct (liveAt _ (atSwap r)) eqn:Y;[|discriminate].
 intro H. injection H as H. set (p:=interpretation (content d) 0 bs).
 destruct (no_stale _ _ _ _ _ _ _ _ _ _ _ F) as [U [V W]].
 destruct (proj1 (frozen_result _ _ _ _ _ _ _ _ _ t F) S) as [_ R].
 destruct (local_write _ _ _ _ _ _ _ _ _ F) as [_ [_ [_ K]]].
 assert (Q:forall current, liveAt (sealed ticket d b) current=true -> unchanged ticket current).
 { intros current E.
   unfold liveAt in E. destruct current;[|discriminate].
   destruct (equalTicket _ _) as [J|];[symmetry;exact J|discriminate]. }
 split;[exact U|]. split;[exact V|]. split;[exact W|].
 split;[exact (Q _ X)|]. split;[exact (Q _ Y)|].
 split;[unfold p;rewrite <-R,<-O;now symmetry|].
 pose proof (freeze_exact (content d) limit bs _ (own_ranges bs) 0 0 ds rs total eq_refl) as C.
 subst doc rev stable. destruct (C F) as [_ [_ [_ [_ E]]]]. now rewrite E in K.
Qed.
Print Assumptions committed_owner.
