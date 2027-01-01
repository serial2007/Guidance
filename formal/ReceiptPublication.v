(* From retained Qt coordinates to a published source. The spelling
   callback supplies only new text. Positions, grants and delta hints are
   obtained from the two actual walks, with no patch argument. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Native NativeEdit Operations Rendering StringEditor
 Selection Restriction Rank Balance Damage Origins IndexedRows Pieces Reload
 Lifetime Outside SourceCall SourceCallProgram WriteState WriteExec WriteCommit
 BlockWriteProgram EditedProgram EditedBlocks BlockCommit ReceiptProgram ReceiptSelection.

Definition Export := Owner->Text.
Definition outputs (emit:Export) (bs:list Owner) : list OwnerValue :=
 map (fun b=>(fst (extent b),snd (extent b),emit b)) bs.

(* Re-evaluating a pure frozen result lets us share the low-level
   publication proof. The diff callback is dead on the raw path. *)
Definition withDerivedGrants limit capacity cap repair r ticket d values doc rev stable rich
                             (diff:Text->Text->list Delta) :=
 let old:=content d in
 match freezeLoop limit (length old) 0 0 doc rev stable values with
 | None=>refuse (atStart r)
 | Some (ds,rs,total)=>
   match spellFrozen old (Some total) ds with
   | None=>refuse (atStart r)
   | Some t=>match rawGrants old old t (Some total) rs with
     | None=>refuse (atStart r)
     | Some gs=>writeOwners limit capacity cap repair r ticket d values doc rev stable gs
         (rawDeltas (length old) total 0 0 rs) (diff old t) rich
     end
   end
 end.

Lemma no_diff capacity tx n gs ds d1 d2 t :
 length gs=length ds ->
 doStage capacity tx false n gs ds d1 t=doStage capacity tx false n gs ds d2 t.
Proof.
 intro H. unfold doStage,stageProposal. rewrite <-H.
 destruct gs as [|g [|h tail]];destruct (valid tx);reflexivity.
Qed.
Theorem derived_does_not_guess limit capacity cap repair r ticket d values doc rev stable rich d1 d2 :
 withDerivedGrants limit capacity cap repair r ticket d values doc rev stable rich d1=
 withDerivedGrants limit capacity cap repair r ticket d values doc rev stable rich d2.
Proof.
 unfold withDerivedGrants,writeOwners.
 destruct (freezeLoop _ _ _ _ _ _ _ _) as [[[ds rs] n]|];[|reflexivity].
 destruct (spellFrozen _ _ _) as [t|];[|reflexivity].
 destruct (rawGrants _ _ _ _ _) as [gs|] eqn:G;[|reflexivity].
 unfold rawGrants in G. destruct (sameText _ _);[|discriminate].
 destruct (Nat.eqb _ _) eqn:N;[|discriminate]. apply eqb_true in N.
 pose proof (@aligned_count _ _ (@grants_and_deltas _ _ _ _ _ _ G)) as A.
 subst n. now rewrite (no_diff capacity (touch ticket d) (length t) gs _ (d1 (content d) t) (d2 (content d) t) t A).
Qed.

Definition writePlan limit capacity cap repair r ticket d view attached negative doc rev stable rich emit :=
 match makePlan view (length (content d)) attached negative with
 | None=>refuse (atStart r)
 | Some bs=>withDerivedGrants limit capacity cap repair r ticket d (outputs emit bs)
                              doc rev stable rich (fun _ _=>[])
 end.

Definition ownsUnit b i := fst (extent b)<=i /\ i<snd (extent b).
Definition protectedUnit v i :=
 forall b, origin v (retained v) 0 0 b -> ownsUnit b i -> False.
Lemma exact_permit emit bs a n :
 permitsBlock (outputs emit bs) a n=true ->
 exists b, member b bs /\ a=fst (extent b) /\ n=snd (extent b)-fst (extent b).
Proof.
 induction bs as [|h t IH];[discriminate|].
 cbn [outputs map permitsBlock]. destruct (andb _ _) eqn:A.
 - intro. apply andb_iff in A as [X Y]. apply eqb_true in X,Y.
   exists h. split;[now left|auto].
 - intro H. destruct (IH H) as [b [M P]]. exists b. split;[now right|exact P].
Qed.
Lemma extent_bounded size stack : increasing size stack ->
 forall b, member b stack -> fst (extent b)<snd (extent b) /\ snd (extent b)<=size.
Proof.
 induction stack as [|h t IH];[intros _ b F;contradiction|].
 intros [_ [B [L R]]] b [->|M];[auto|exact (IH R _ M)].
Qed.
Lemma protected_outside v size live neg bs emit i :
 makePlan v size live neg=Some bs ->
 protectedUnit v i -> outside (permitsBlock (outputs emit bs)) i.
Proof.
 intros P H a n G L R.
 destruct (exact_permit _ _ _ _ G) as [b [M [U V]]]. subst a n.
 destruct (plan_provenance _ _ _ _ _ P) as [_ [_ [_ [[s [S [K _]]] O]]]].
 pose proof (O b M) as B.
 rewrite K in M. apply (proj1 (reversed_members _ _)) in M.
 destruct (extent_bounded _ _ S _ M) as [T _].
 apply (H b B). split;[exact L|].
 assert (E:fst (extent b)<=snd (extent b)) by exact (trans (le_S _ _ (le_n _)) T).
 now rewrite (split_order _ _ (proj1 (le_bool _ _) E)) in R.
Qed.

Theorem publication limit capacity cap repair r ticket d v attached negative doc rev stable rich emit dest :
 soundRoot d -> hasLegacyFooter (content d)=false ->
 writePlan limit capacity cap repair r ticket d v attached negative doc rev stable rich emit=(true,dest) ->
 exists bs, makePlan v (length (content d)) attached negative=Some bs /\
 let p:=interpretation (content d) 0 (outputs emit bs) in
 doc=false /\ rev=false /\ stable=true /\
 unchanged ticket (atStart r) /\ unchanged ticket (atSwap r) /\
 dest=Some (storeAt (bump cap ticket) (whole (after p) rich (endingBasis d))) /\
 (forall i, i<length (content d) -> protectedUnit v i ->
   exists j, relocate p i=Some j /\ j<length (after p) /\ get (after p) j=get (content d) i).
Proof.
 intros D N. unfold writePlan,withDerivedGrants.
 destruct (makePlan _ _ _ _) as [bs|] eqn:P;[|discriminate].
 destruct (freezeLoop _ _ _ _ _ _ _ _) as [[[ds rs] total]|];[|discriminate].
 destruct (spellFrozen _ _ _) as [t|];[|discriminate].
 destruct (rawGrants _ _ _ _ _) as [gs|];[|discriminate].
 intro H. pose proof (committed_owner limit capacity cap repair r ticket d (outputs emit bs) doc rev stable gs _ [] rich dest D N H) as J.
 destruct J as [A [B [C [X [Y [Z F]]]]]].
 exists bs. split;[reflexivity|].
 split;[exact A|]. split;[exact B|]. split;[exact C|]. split;[exact X|].
 split;[exact Y|]. split;[exact Z|]. intros i L I. apply F;[exact L|].
 exact (protected_outside _ _ _ _ _ _ _ P I).
Qed.
Print Assumptions derived_does_not_guess.
Print Assumptions publication.
