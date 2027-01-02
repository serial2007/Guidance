(* Join the two recovery loops by occurrence, not by candidate text.
   Buffer coordinates can differ from original coordinates and several
   adjacent inputs may have the very same spelling. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Native NativeEdit Operations Rendering StringEditor
 Rank Balance Selection Restriction Damage Reload Pieces Lifetime WriteState WriteExec
 GapProgram GapBinding GapProgress GapRoute RecoveryWindow RecoveryBounds SparseReplay
 RecoveryBatch IntermediateSeams OwnerVersions.
Require OwnerSpan NoteOrder ReceiptSelection PublishedRuns SourceSurvival SeamReparse QtSlices.

Inductive Request :=
 | Hidden (a z:nat) (wire:Text) (obs:Live)
 | BodyInput (prior next:option nat) (missingLeft:bool) (block:Body)
             (render:Writers) (observer:Reader) (candidates:list Window) (obs:Live).
Definition originalSpan prior next missing b :=
 match slot b with
 | Some span=>span
 | None=>recover prior next (firstRaw b) (lastRaw b) missing false end.
Definition prepare source r :=
 match r with
 | Hidden a z wire obs=>Fixed a z wire obs
 | BodyInput prior next missing block w read windows obs=>
   let '(a,z):=originalSpan prior next missing block in
   Visible a z (fun l h=>publishGap source l h w block read windows) obs
     (match slot block with Some _=>true|None=>false end)
 end.
Definition entireExtent b:=
 OwnerSpan.exact (currentRows b) (atStart b) (atStop b) /\
 (ReceiptProgram.inCode (firstBlock b)=true->
    atStart b<=fst (ReceiptProgram.codeLimits (firstBlock b))) /\
 (ReceiptProgram.inCode (lastBlock b)=true->
    snd (ReceiptProgram.codeLimits (lastBlock b))<=atStop b) /\
 match frame (startRow b),endFrame b with
 | None,None=>True
 | Some l,Some r=>table (name (field l))=table (name (field r)) /\
                 atStart b=firstPos l /\ atStop b=lastPos l
 | _,_=>False end.
Lemma full_range b:completeRange b=true->entireExtent b.
Proof.
 unfold completeRange,entireExtent,ColumnKernel.whole,firstLocation,lastLocation.
 destruct (OwnerSpan.locate 0 (atStart b) (currentRows b)) as [[a h]|] eqn:X;[|discriminate].
 destruct (OwnerSpan.locate 0 (atStop b) (currentRows b)) as [[l z]|] eqn:Y;[|discriminate].
 intros [H T]%andb_iff. repeat rewrite andb_iff in H.
 destruct H as [[[[N A] B] L] R]. apply eqb_true in A,B. subst a z.
 split;[eapply OwnerSpan.whole;[apply le_bool;exact N|exact X|exact Y]|].
 split.
 - intros E. rewrite E in L. cbn [andb] in L. destruct (Nat.ltb _ _) eqn:C in L;[discriminate|].
   now apply le_bool,less_true.
 - split.
   + intros E. rewrite E in R. cbn [andb] in R. destruct (Nat.ltb _ _) eqn:C in R;[discriminate|].
     now apply le_bool,less_true.
   + destruct (frame (startRow b)),(endFrame b);try discriminate;try exact I.
     repeat rewrite andb_iff in T. destruct T as [G [[[[_ A] B] _] _]].
     apply eqb_true in G,A,B. auto.
Qed.
Require MarkupProgram BreakProgram OwnerPath.
Definition readSpaces (wire:Text):=
 if OwnerPath.equal wire continued then 0 else
 S (MarkupProgram.additional (length wire-1) (MarkupProgram.reserved false true false)).
Lemma lineCount n:length (BreakProgram.breaks n)=n.
Proof. induction n;cbn;congruence. Qed.
Lemma countSpaces n:2<=n->
 readSpaces (BreakProgram.breaks n)=S (MarkupProgram.additional (n-1) 2).
Proof.
 destruct n as [|[|n]];intros E;try solve [inversion E;inversion H0].
 unfold readSpaces. rewrite lineCount. reflexivity.
Qed.
Lemma space_roundtrip source a z previous current:
 let bytes:=frameWrite source a z previous current in
 (previous=current /\ bytes=selected source a (z-a)) \/
 (previous<>current /\ readSpaces bytes=current).
Proof.
 cbv zeta. unfold frameWrite. destruct (Nat.eqb previous current) eqn:X.
 - left. split;[now apply eqb_true|reflexivity].
 - right. split;[intro H;subst;rewrite self_equal in X;discriminate|].
   destruct current as [|[|n]];[reflexivity|reflexivity|].
   change (readSpaces (BreakProgram.breaks (S (S (n+2))))=S (S n)).
   rewrite countSpaces by (apply le_n_S,le_n_S,le_0_n).
   rewrite (comm n 2). reflexivity.
Qed.
Definition describes source r i :=
 let a:=GapProgram.first i in let z:=GapProgram.past i in
 match r with
 | Hidden l h wire obs=>a=l /\ z=h /\ value i=wire /\ current i=obs
 | BodyInput _ _ _ b w read windows obs=>
   let content:=bodyGap source a z w b read windows in
   current i=obs /\ value i=publishGap source a z w b read windows /\
   match frameCounts a z b with
   | Some (prior,total)=>slot b=Some (a,z) /\
     ((prior=total /\ value i=selected source a (z-a)) \/
      (prior<>total /\ readSpaces (value i)=total))
   | None=>if entire a z b then
     slot b=Some (a,z) /\ entireExtent b /\
     value i=fullWrite w b
   else
   value i=finish source a b content /\
   skipn (length (leading source a b content)) (value i)=content /\
   (virtualExit b=true -> a=length source -> content<>[] ->
      exists more,value i=LF::more) /\
   Delivery source a z w b read windows content /\
   gridDelivery source a z b read windows content /\
   (forall c,firstField b=Some c ->endCell c<atStop b ->
     let '(l,r):=zone source a z (firstRaw b) (lastRaw b) (erased b) in
     let '(x,y):=StructuralProgram.inner l r (firstRaw b) (lastRaw b) (erased b) in
     content=tryAll source a z l r read windows
        (StructuralProgram.replaceInside source a z x y (liveGap source x y w b)))
   end
 end.
Lemma finish_exact source a b content:
 skipn (length (leading source a b content)) (finish source a b content)=content /\
 (virtualExit b=true->a=length source->content<>[]->
   exists more,finish source a b content=LF::more).
Proof.
 split.
 - unfold finish. generalize (leading source a b content). intro prefix.
   induction prefix;[reflexivity|exact IHprefix].
 - intros V -> N. destruct content as [|ch t];[contradiction|].
   unfold finish,leading. rewrite self_equal,V.
   destruct (Nat.eqb ch LF) eqn:E.
   + apply eqb_true in E. subst. now exists t.
   + exists (LF::ch::t). reflexivity.
Qed.
Lemma derived source r i :
 resultOf (prepare source r) i ->
 GapProgram.first i<=GapProgram.past i ->GapProgram.past i<=length source ->
 describes source r i.
Proof.
 destruct r as [l h wire obs|p n missing b w read wins obs];[auto|].
 cbn [prepare]. destruct (originalSpan _ _ _ _) as [a z].
 intros [E K] L R. split;[exact K|]. split;[exact E|]. rewrite E. unfold publishGap.
 destruct (frameCounts _ _ b) as [[prior total]|] eqn:Bound.
 { split;[|apply space_roundtrip].
   unfold frameCounts in Bound. destruct (slot b) as [[l h]|];[|discriminate].
   destruct (frameSpaces b);[|discriminate].
   destruct (andb _ _) eqn:S;[|discriminate].
   apply andb_iff in S as [[X Z]%andb_iff _]. apply eqb_true in X,Z. now subst. }
 destruct (entire _ _ b) eqn:W.
 { unfold entire in W. destruct (slot b) as [[l h]|] eqn:X;[|discriminate].
   apply andb_iff in W as [[A Z]%andb_iff V]. apply eqb_true in A,Z.
   subst l h. split;[reflexivity|]. split;[now apply full_range|reflexivity]. }
 split;[reflexivity|]. pose proof (classified source (GapProgram.first i) (GapProgram.past i) w b read wins L R) as D.
 destruct (finish_exact source (GapProgram.first i) b (bodyGap source (GapProgram.first i) (GapProgram.past i) w b read wins)) as [Y V].
 split;[exact Y|]. split;[exact V|]. split;[exact D|]. split;[now apply (selected_grid _ _ _ _ _ _ _ _ D)|].
 intros c F X. exact (crosses_cell _ _ _ _ _ _ _ _ F X).
Qed.
Lemma ordered_at source ticket xs :forall cursor,
 authorizedInputs source ticket cursor xs ->
 forall l i t,xs=l++i::t -> GapProgram.first i<=GapProgram.past i /\ GapProgram.past i<=length source.
Proof.
 induction xs as [|h xs IH];intros cursor A [|j l] i t E;try discriminate.
 - cbn [app] in E. injection E as <- <-. cbn [authorizedInputs] in A. tauto.
 - cbn [app] in E. injection E as _ E.
   destruct A as [_ [_ [_ [_ [_ [_ T]]]]]]. exact (IH _ T _ i _ E).
Qed.

Lemma logical_bound source ticket xs :forall cursor,
 authorizedInputs source ticket cursor xs ->NativeEdit.legal source cursor (plan source cursor xs).
Proof.
 induction xs as [|h t IH];intros cursor A;[exact I|].
 destruct A as [P [Q [Z [L [R [_ T]]]]]].
 pose proof (count_gap P) as X. pose proof (count_gap Q) as Y.
 assert (D:length (selected source cursor (GapProgram.first h-cursor))=GapProgram.first h-cursor).
 { apply SourceCall.selected_size. rewrite X. apply le_bool. exact (trans Q Z). }
 assert (K:length (selected source (GapProgram.first h) (GapProgram.past h-GapProgram.first h))=
    GapProgram.past h-GapProgram.first h).
 { apply SourceCall.selected_size. rewrite Y. now apply le_bool. }
 cbn [plan NativeEdit.legal]. rewrite D,K,X,Y. auto.
Qed.

Definition pendingOf v requests:=map (prepare (raw v)) requests.
Definition issuedTo v requests:=bindRecovery (raw v) (pendingOf v requests).
Definition schedule v requests:=plan (raw v) 0 (issuedTo v requests).
Definition controls capacity v requests obs :=
 let source:=raw v in let ticket:=stamp (store v) in
 let rs:=pendingOf v requests in
 SourceCallProgram.hasLegacyFooter source=false /\
 NoteOrder.History source (NoteOrder.notes rs) /\ NoteOrder.live ticket rs /\
 peak (schedule v requests)<=capacity /\
 unchanged ticket (WriteState.atStart obs) /\ unchanged ticket (atSwap obs).
Definition receipts v requests w :=
 forall pre r post,requests=pre++r::post ->
 exists l i t,issuedTo v requests=l++i::t /\ length l=length pre /\
 describes (raw v) r i /\
 selected (raw w) (length (prefix (raw v) 0 l (GapProgram.first i))) (length (value i))=value i.
Lemma reported v requests w :
 authorizedInputs (raw v) (stamp (store v)) 0 (issuedTo v requests) ->
 positioned (raw v) (raw w) (pendingOf v requests) (issuedTo v requests) ->
 receipts v requests w.
Proof.
 intros A Positions pre r post E.
 assert (B:pendingOf v requests=map (prepare (raw v)) pre++
       prepare (raw v) r::map (prepare (raw v)) post).
 { unfold pendingOf. rewrite E,QtSlices.mapped_join. reflexivity. }
 destruct (Positions _ _ _ B) as [l [i [t [D [L [K W]]]]]].
 exists l,i,t. split;[exact D|]. split;[now rewrite ScopeBoundaries.map_length in L|].
 destruct (ordered_at _ _ _ _ A _ _ _ D) as [S Z].
 split;[exact (derived _ _ _ K S Z)|exact W].
Qed.

(* Check the same request in the independent final text. All earlier
   changes contribute their actual emitted lengths, including deletions. *)
Definition exclusive source requests published :=
 forall pre a z f o post,requests=pre++Visible a z f o true::post->
 match RecoveryBounds.available source pre a z post with
 | true=>exists prior more,
       bindRecovery source requests=prior++input a z None (f a z) o::more /\
       length prior=length pre /\
       selected published (length (prefix source 0 prior a)) (length (f a z))=f a z
 | false=>hiddenEnd pre>a \/ a>z \/ z>length source \/
           z>fst (upper post (length source)) \/ Native.seam source a=false \/ Native.seam source z=false
 end.
Theorem protected_payload source requests:
 exclusive source requests (after (plan source 0 (bindRecovery source requests))).
Proof.
 intros pre a z f o post ->. destruct (RecoveryBounds.available _ _ _ _ _) eqn:H.
 - destruct (reserved_position _ _ _ _ f o _ H) as [prior [more [B L]]].
   exists prior,more. split;[exact B|]. split;[exact L|]. rewrite B,decomposition.
   apply copy_exact.
 - unfold RecoveryBounds.available in H.
   assert (N:forall x y,Nat.leb x y=false->x>y).
   { intros x y V. destruct (Nat.ltb y x) eqn:Q.
     - now apply le_bool.
     - apply less_true in Q. congruence. }
   destruct (Nat.leb (hiddenEnd pre) a) eqn:E;[|left;now apply N].
   right. destruct (Nat.leb a z) eqn:G;[|left;now apply N].
   right. destruct (Nat.leb z (length source)) eqn:L;[|left;now apply N].
   right. destruct (Nat.leb z (fst (upper post (length source)))) eqn:Z;[|left;now apply N].
   right. destruct (Native.seam source a), (Native.seam source z);intuition discriminate.
Qed.
Definition actual capacity ceiling repair obs v requests rich :=
 publishGaps capacity ceiling repair obs (stamp (store v)) (WriteState.image (store v))
             (issuedTo v requests) rich.
Definition outcome base capacity ceiling repair obs v requests rich w :=
 let p:=schedule v requests in
 actual capacity ceiling repair obs v requests rich=Some (true,Some (store w)) /\
 validVersion base ceiling capacity w /\
 precedes (stamp (store v)) (stamp (store w)) /\
 receipts v requests w /\
 (forall i,i<length (raw v) ->kept (issuedTo v requests) i ->
   exists j,Outside.relocate p i=Some j /\ j<length (raw w) /\ Native.get (raw w) j=Native.get (raw v) i) /\
 respects v w p /\ SourceSurvival.RetainedAfter base (raw w) (pages w) /\
 exclusive (raw v) (pendingOf v requests) (raw w).
Theorem recover_version base capacity ceiling repair obs v requests rich :
 validVersion base ceiling capacity v ->
 controls capacity v requests obs ->
 outcome base capacity ceiling repair obs v requests rich
         (advanceVersion ceiling v rich (schedule v requests)).
Proof.
 intros [J [D [L W]]] [N [H [T [F [X Y]]]]].
 pose proof (NoteOrder.derived_grants _ _ _ H T) as A.
 fold (issuedTo v requests) in A.
 destruct (RecoveryBatch.publish capacity ceiling repair obs (stamp (store v))
    (WriteState.image (store v)) (pendingOf v requests) rich D N H T L F X Y)
   as [Call [Root [Fit [Position [Outside _]]]]].
 set (p:=schedule v requests). assert (B:before p=raw v) by exact (recovers _ _ _ _ A).
 destruct (PublishedRuns.bounded_root base capacity p (raw v) (pages v)
    B W L F (logical_bound _ _ _ _ A)) as [U Same].
 split;[exact Call|]. split.
 - split;[exact (bounded_counter J)|]. split;[exact Root|]. split;[exact Fit|exact (proj1 U)].
 - split;[apply advances|]. split;[apply reported;assumption|].
   split;[exact Outside|]. split;[|split;[exact U|apply protected_payload]]. split;[exact Same|].
   intros i j K x. eapply iff_trans;[exact (Same j x)|].
   exact (PublishedRuns.shifted_units _ _ _ K 0 (pages v) x).
Qed.
Print Assumptions recover_version.
