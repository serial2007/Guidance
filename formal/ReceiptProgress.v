(* Positive path. Raw grants and private spelling are computed, not
   assumed to exist. No diff, success flag or claimed result is supplied. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Native NativeEdit Operations Rendering StringEditor
 Selection Restriction Rank Balance Damage Origins IndexedRows Pieces Reload
 Lifetime Outside KeptRuns GrantProgram SourceCall SourceCallProgram WriteState
 WriteExec WriteCommit WriteStage BlockWriteProgram EditedProgram EditedBlocks
 BlockCommit ReceiptProgram ReceiptSelection ReceiptPublication.

Lemma build_stage capacity ticket d t gs ds notes :
 soundRoot d -> length gs=length ds ->
 rawStage capacity (content d) t gs ds=Some (t,t,notes) ->
 exists b,doStage capacity (touch ticket d) false (length t) gs ds [] t=Some b.
Proof.
 intros R Count. unfold rawStage,doStage,stageProposal,sameUnits.
 cbn [touch WriteState.basis staged valid privateTree]. rewrite self_equal.
 cbn [orb andb negb].
 destruct (sameText (content d) t) as [E|E],(sameText t (content d)) as [U|U];
 try congruence.
 - intros. eexists. reflexivity.
 - rewrite <-Count. destruct gs as [|g [|h rest]];[discriminate| |].
   + cbn [length Nat.ltb Nat.leb empty negb orb]. unfold singleStage.
     destruct (proposeOne _ _ _ _) eqn:A;[|discriminate].
     destruct (pieceAllowed _ _ _ _ _);[|discriminate]. intros. eexists. reflexivity.
   + change (Nat.ltb 1 (length (g::h::rest))) with true.
     cbn [empty negb orb]. unfold multiStage.
     destruct (andb _ _);[|discriminate].
     destruct (stageRanges _ _ _ _ _ _ _);[|discriminate].
     destruct (privatePieces _ _ _ _ _ _);[|discriminate].
     intros. eexists. reflexivity.
Qed.

Lemma single_progress capacity l d v r :
 let p:=Change l d v (Tail r) in
 (length d<>0 \/ length v<>0) -> storeReady capacity l d v r ->
 exists gs notes, rawGrants (before p) (before p) (after p) (Some (length (after p)))
    (planRuns 0 0 p)=Some gs /\
 rawStage capacity (before p) (after p) gs
    (rawDeltas (length (before p)) (length (after p)) 0 0 (planRuns 0 0 p))=
    Some (after p,after p,notes).
Proof.
 intros p NE Ready. destruct Ready as [Size [L [R Scalar]]].
 pose proof (inside_original [] l d r) as P. cbn [app length Nat.add] in P.
 pose proof (single_grants _ _ _ v P) as G.
 pose proof (single_storage capacity _ _ _ v
   (rawDeltas (length (before p)) (length (after p)) 0 0 (planRuns 0 0 p)) P L R) as S.
 assert (A:andb (Nat.eqb (length d) 0) (Nat.eqb (length v) 0)=false).
 { destruct d,v;try reflexivity. destruct NE;contradiction. }
 rewrite A in G,S. cbn [andb] in G,S.
 pose proof (@storage_complete capacity l d v r (conj Size (conj L (conj R Scalar)))) as B.
 assert (Z:Nat.leb (length l+length d) (length (l++d++r))=true).
 { rewrite !length_app,assoc. apply le_plus. }
 pose proof (candidate_value (l++d++r) v _ _ (le_plus _ _) Z) as V.
 fold (splice (l++d++r) (length l) (length d) v) in V.
 cbv zeta in S. rewrite V,B in S.
 pose proof (replacement_sizes _ _ _ v P) as [_ [_ K]].
 rewrite <-K in G. rewrite write_exact in G,S.
 replace (length (l++d++r)-(length l+length d)) with (length r) in G by (rewrite !length_app,assoc,sub_plus;reflexivity).
 assert (H:planRuns 0 0 p=sides (length l) (length d) (length v) (length r)).
 { unfold p,sides. cbn [planRuns length Nat.add]. unfold keepRun.
   destruct (Nat.eqb (length l) 0),(Nat.eqb (length r) 0);reflexivity. }
 exists [grant (length l) (length l+length d)].
 destruct (sameText (l++d++r) (l++v++r)) as [E|E];cbn [before after] in *.
 - exists []. split;[rewrite H;exact G|]. assert (X:before p=after p) by exact E. rewrite E,X in S. now rewrite X.
 - eexists. split;[rewrite H;exact G|exact S].
Qed.

(* The source builder keeps the individual owner edits. The raw stage
   only observes their two spellings and the retained runs. *)
Theorem staged_partition limit capacity cap repair r ticket d v attached negative rich emit bs ds rs n q :
 makePlan v (length (content d)) attached negative=Some bs ->
 freezeLoop limit (length (content d)) 0 0 false false true (outputs emit bs)=Some (ds,rs,n) ->
 let p:=interpretation (content d) 0 (outputs emit bs) in
 before q=before p -> after q=after p -> planRuns 0 0 q=planRuns 0 0 p ->
 soundRoot d -> hasLegacyFooter (content d)=false ->
 unchanged ticket (atStart r) -> unchanged ticket (atSwap r) ->
 NativeEdit.legal (content d) 0 p ->
 1<=length (instructions 0 0 q) -> separated true q -> NativeEdit.legal (before q) 0 q ->
 length (content d)<=capacity -> length (after p)<=capacity -> privateReady capacity [] q ->
 writePlan limit capacity cap repair r ticket d v attached negative false false true rich emit=
 replaceRoot cap ticket (whole (after p) rich (endingBasis d)).
Proof.
 intros P F p Qold Qnew Qruns D N X Y Orig Has Sep L A B K.
 pose proof (freeze_exact (content d) limit _ _ (own_ranges (outputs emit bs))
       0 0 ds rs n eq_refl F) as [Old [_ [_ [R T]]]].
 fold p in Old,R,T. change (before p=content d) in Old.
 change (n=length (after p)) in T.
 assert (S:spellFrozen (content d) (Some n) ds=Some (after p)).
 { apply (proj2 (frozen_result _ _ _ _ _ _ _ _ _ _ F));auto. }
 assert (G:exists gs notes,
  rawGrants (content d) (content d) (after p) (Some n) rs=Some gs /\
  rawStage capacity (content d) (after p) gs (rawDeltas (length (content d)) n 0 0 rs)=
   Some (after p,after p,notes)).
 { rewrite <-Old,<-Qold in A |- *. rewrite <-Qnew in B. rewrite <-R,T,<-Qruns,<-Qnew.
   clear F S R T Qold Qnew Qruns.
   destruct q as [tail|l gone value rest].
   - inversion Has.
   - destruct rest as [tail|k e w rest].
     + destruct Sep as [_ [Changed _]]. destruct K as [Ready _]. cbn [app before] in Ready.
       apply single_progress;assumption.
     + destruct (@many_gaps capacity (Change l gone value (Change k e w rest))
           Sep (le_n_S _ _ (le_n_S _ _ (le_0_n _))) L (fun _=>conj A (conj B K))) as [gs [G W]].
       exists gs, (planReceipts (Change l gone value (Change k e w rest))). auto. }
 destruct G as [gs [notes [G W]]].
 pose proof G as H. unfold rawGrants in H. destruct (sameText _ _) in H;[|contradiction].
 rewrite T,self_equal in H. rewrite T in W.
 pose proof (@aligned_count _ _ (@grants_and_deltas _ _ _ _ _ _ H)) as Count.
 destruct (build_stage capacity ticket d (after p) _ _ _ D Count W) as [b Stage].
 unfold writePlan. rewrite P. unfold withDerivedGrants,writeOwners. rewrite F,S,G,T,Stage.
 destruct (stage_exact _ (touch ticket d) _ _ _ _ _ _ _ D Stage) as [_ [_ [O V]]].
 rewrite direct_swap;[|exact N|unfold agrees;congruence].
 assert (J:forall state, unchanged ticket state -> liveAt (sealed ticket d b) state=true).
 { intros [s|] M;[|contradiction]. unfold liveAt. cbn [sealed issued].
   destruct (equalTicket _ _);[reflexivity|]. unfold unchanged in M. congruence. }
 now rewrite (J _ X),(J _ Y),O.
Qed.
Theorem successful_publication limit capacity cap repair r ticket d v attached negative rich emit bs ds rs n :
 makePlan v (length (content d)) attached negative=Some bs ->
 freezeLoop limit (length (content d)) 0 0 false false true (outputs emit bs)=Some (ds,rs,n) ->
 let p:=interpretation (content d) 0 (outputs emit bs) in
 soundRoot d -> hasLegacyFooter (content d)=false ->
 unchanged ticket (atStart r) -> unchanged ticket (atSwap r) ->
 1<=length (instructions 0 0 p) -> separated true p -> NativeEdit.legal (content d) 0 p ->
 length (content d)<=capacity -> length (after p)<=capacity -> privateReady capacity [] p ->
 writePlan limit capacity cap repair r ticket d v attached negative false false true rich emit=
 replaceRoot cap ticket (whole (after p) rich (endingBasis d)).
Proof.
 intros P F p D N X Y Has Sep L A B K.
 pose proof (proj1 (EditedBlocks.local_write _ _ _ _ _ _ _ _ _ F)) as E.
 fold p in E.
 exact (staged_partition limit capacity cap repair r ticket d v attached negative rich emit bs ds rs n p
          P F eq_refl eq_refl eq_refl D N X Y L Has Sep
          (eq_ind_r (fun s=>NativeEdit.legal s 0 p) L E) A B K).
Qed.
Print Assumptions successful_publication.

(* Forward order is obtained from the accumulator invariant. In
   particular no positive-length interval can be exported twice. *)
Fixpoint chain size x (values:list OwnerValue) :=
 match values with
 | []=>x<=size
 | (a,z,_)::rest=>x<=a /\ a<z /\ z<=size /\ chain size z rest
 end.
Lemma order_from_stack size emit stack : increasing size stack ->
 forall tail, chain size (highWater stack) (outputs emit tail) ->
 chain size 0 (outputs emit (unstack stack++tail)).
Proof.
 induction stack as [|b rest IH];[intros;assumption|].
 intros [A [B [C O]]] tail T. cbn [unstack]. rewrite <-app_assoc.
 apply IH;[exact O|]. cbn [app outputs map chain]. auto.
Qed.

Lemma accepts_room limit y k m : y+(k+m)<=limit -> room limit y k m=true.
Proof.
 intro H. pose proof (proj1 (le_bool _ _) H) as N.
 pose proof (suffix_fits _ _ _ N) as Q.
 unfold room. apply andb_iff. split;[apply andb_iff;split|exact (suffix_fits _ _ _ Q)].
 - apply le_bool. exact (trans (plus_left _ _) H).
 - exact (leb_chain _ _ _ (le_plus _ _) Q).
Qed.
Lemma freeze_fits old limit values : forall x y,
 chain (length old) x values ->
 y+length (after (interpretation old x values))<=limit ->
 exists ds rs n,freezeLoop limit (length old) x y false false true values=Some (ds,rs,n).
Proof.
 induction values as [|[[a z] v] tail IH];intros x y O H.
 - cbn [chain] in O. cbn [after interpretation] in H.
   rewrite consumed in H by now apply le_bool.
   assert (K:y+((length old-x)+0)<=limit) by now rewrite <-plus_n_O.
   cbn [freezeLoop]. unfold frozenEnd. rewrite (accepts_room _ _ _ _ K).
   do 3 eexists;reflexivity.
 - destruct O as [A [Z [L T]]].
   assert (D:a<=length old) by exact (trans (trans (le_S _ _ (le_n a)) Z) L).
   assert (E:length (selected old x (a-x))=a-x).
   { apply selected_size. rewrite (split_order _ _ (proj1 (le_bool _ _) A)). now apply le_bool. }
   cbn [interpretation after] in H. rewrite !length_app,E,(assoc (a-x)),(assoc y) in H.
   destruct (IH z _ T H) as [ds [rs [n K]]].
   pose proof (accepts_room _ _ _ _ (trans (plus_left _ _) H)) as Fit.
   cbn [freezeLoop]. unfold BlockWriteProgram.ordered.
   rewrite (proj1 (le_bool _ _) A),(proj1 (le_bool _ _) L),Fit,K.
   assert (B:Nat.ltb a z=true) by (apply le_bool,Z).
   rewrite B. do 3 eexists;reflexivity.
Qed.

(* No success premise for freezing, assembling, deriving grants, staging
   or publication. Preconditions describe the input index, size, legal
   UTF-16 boundaries, intermediate scalar values and revision leases. *)
Theorem admitted_edit limit capacity cap repair r ticket d v rich emit bs :
 makePlan v (length (content d)) true false=Some bs ->
 let p:=interpretation (content d) 0 (outputs emit bs) in
 soundRoot d -> hasLegacyFooter (content d)=false ->
 unchanged ticket (atStart r) -> unchanged ticket (atSwap r) ->
 length (after p)<=limit ->
 separated true p -> NativeEdit.legal (content d) 0 p ->
 length (content d)<=capacity -> length (after p)<=capacity -> privateReady capacity [] p ->
 writePlan limit capacity cap repair r ticket d v true false false false true rich emit=
 replaceRoot cap ticket (whole (after p) rich (endingBasis d)).
Proof.
 intros P p D N X Y H Sep L A B K.
 destruct (plan_provenance _ _ _ _ _ P) as [_ [_ [_ [[s [S [U J]]] _]]]].
 assert (O:chain (length (content d)) 0 (outputs emit bs)).
 { pose proof (order_from_stack _ emit _ S []) as F.
   assert (nilapp:forall l:list Owner,l++[]=l) by (induction l;cbn;congruence).
   rewrite nilapp,<-U in F. apply F. destruct s as [|h t];[contradiction|exact (proj1 (proj2 (proj2 S)))]. }
 assert (I:1<=length (instructions 0 0 p)).
 { destruct s as [|h t];[contradiction|].
   assert (M:member h bs) by (rewrite U;apply (proj2 (reversed_members h (h::t)));now left).
   unfold p. destruct bs;[contradiction|]. cbn [outputs map interpretation instructions length].
   apply le_n_S,le_0_n. }
 destruct (freeze_fits (content d) limit _ 0 0 O H) as [ds [rs [n F]]].
 exact (successful_publication limit capacity cap repair r ticket d v true false rich emit
     bs ds rs n P F D N X Y I Sep L A B K).
Qed.
Print Assumptions freeze_fits.
Print Assumptions admitted_edit.
