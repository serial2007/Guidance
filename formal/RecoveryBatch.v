(* From the ordered input stream to the actual persistent-root commit.
   Preserve input rank, chosen spelling, and every unit outside the
   issued intervals, including repeated or zero-width edits. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Native NativeEdit Operations Rendering StringEditor
 Rank Balance Selection Restriction Damage Reload Pieces Lifetime WriteState WriteExec
 GapProgram GapBinding GapProgress RecoveryBounds SparseReplay
 EditedProgram EditedBlocks Proposal Outside IntermediateSeams.
Require NoteOrder ReceiptSelection SeamReparse.

Definition spans xs:list OwnerValue :=map (fun i=>(GapProgram.first i,GapProgram.past i,value i)) xs.
Definition allow xs:=permitsBlock (spans xs).
Lemma authorized old ticket xs mask :forall x,
 authorizedInputs old ticket x xs ->authorizedBy mask (spans xs) ->
 scoped mask x (plan old x xs).
Proof.
 induction xs as [|i xs IH];intros x G A;[exact I|].
 destruct G as [L [R [Z [_ [_ [_ T]]]]]]. destruct A as [B K].
 cbn [plan scoped].
 assert (P:length (selected old x (first i-x))=first i-x).
 { apply SourceCall.selected_size. rewrite (count_gap L). apply le_bool. exact (trans R Z). }
 assert (Q:length (selected old (first i) (past i-first i))=past i-first i).
 { apply SourceCall.selected_size. rewrite (count_gap R). now apply le_bool. }
 rewrite P,Q,(count_gap L),(count_gap R). auto.
Qed.
Definition kept xs pos :=
 forall i,ReceiptSelection.member i xs -> first i<=pos ->pos<past i ->False.
Lemma outside_kept old ticket xs pos :forall x,
 authorizedInputs old ticket x xs ->kept xs pos ->outside (allow xs) pos.
Proof.
 induction xs as [|i xs IH];intros x G K a n A L R;[discriminate|].
 destruct G as [_ [B [_ [_ [_ [_ T]]]]]].
 cbn [allow spans map permitsBlock] in A.
 destruct (andb _ _) eqn:D.
 - apply andb_iff in D as [P N]. apply eqb_true in P,N. subst.
   rewrite (count_gap B) in R. exact (K i (or_introl eq_refl) L R).
 - exact (IH _ T (fun y M=>K y (or_intror M)) _ _ A L R).
Qed.
Theorem untouched old ticket xs :
 authorizedInputs old ticket 0 xs ->
 forall i,i<length old ->kept xs i ->
 let p:=plan old 0 xs in
 exists j,relocate p i=Some j /\ j<length (after p) /\ get (after p) j=get old i.
Proof.
 intros G i K U p. pose proof (recovers _ _ _ _ G) as B. change (before p=old) in B.
 pose proof (authorized _ _ _ _ _ G (own_ranges (spans xs))) as S.
 assert (N:i<length (before p)) by now rewrite B.
 destruct (@pointwise p (allow xs) 0 i S N (outside_kept _ _ _ _ _ G U)) as [j [L [Z R]]].
 exists j. now rewrite <-B.
Qed.

Definition resultOf req i :=
 match req with
 | Fixed a z w obs=>first i=a /\ past i=z /\ value i=w /\ current i=obs
 | Visible _ _ f obs _=>value i=f (first i) (past i) /\ current i=obs
 end.
Inductive Linked:list Pending->list Input->Prop:=
 | done:Linked [] []
 | step r rs i xs:resultOf r i -> Linked rs xs -> Linked (r::rs) (i::xs).
Lemma attached s rs : forall top floor,
 Linked rs (bindLeft s floor (snd (upper rs top))).
Proof.
 induction rs as [|[a z w obs|l r f obs pinned] t IH];intros top floor;[constructor| |];
 cbn [upper];specialize (IH top);destruct (upper _ _) as [cap ys];cbn [bindLeft snd];
 constructor;[repeat split|apply IH|repeat split|apply IH].
Qed.
Theorem same_occurrences s rs :
 Linked rs (bindRecovery s rs) /\ length (bindRecovery s rs)=length rs.
Proof.
 pose proof (attached s rs (length s) 0) as H.
 fold (bindRecovery s rs) in H. split;[exact H|]. induction H;cbn;congruence.
Qed.
Lemma matching_input pre r post:forall xs,Linked (pre++r::post) xs ->
 exists l i t,xs=l++i::t /\ length l=length pre /\ resultOf r i /\ Linked pre l /\ Linked post t.
Proof.
 induction pre as [|h pre IH];intros xs H;inversion H;subst.
 - exists [],i,xs0. split;[reflexivity|]. split;[reflexivity|]. split;[assumption|].
   split;[constructor|assumption].
 - match goal with T:Linked (pre++r::post) _|-_ =>
     destruct (IH _ T) as [l [j [t [E [L [J [F R]]]]]]] end.
   exists (i::l),j,t. subst. split;[reflexivity|]. split;[cbn;now f_equal|].
   split;[exact J|]. split;[now constructor|exact R].
Qed.

Fixpoint prefix old x prior a :=
 match prior with
 | []=>selected old x (a-x)
 | i::t=>selected old x (first i-x)++value i++prefix old (past i) t a
 end.
Lemma decomposition old prior i tail:forall x,
 after (plan old x (prior++i::tail))=
 prefix old x prior (first i)++value i++after (plan old (past i) tail).
Proof.
 induction prior as [|h t IH];intro x;[reflexivity|]. cbn [plan prefix app after].
 rewrite IH. now rewrite <-!app_assoc.
Qed.
Definition positioned old output requests inputs :=
 forall pre r post,requests=pre++r::post ->
 exists l i t, inputs=l++i::t /\ length l=length pre /\ resultOf r i /\
 selected output (length (prefix old 0 l (first i))) (length (value i))=value i.
Theorem exact_positions old rs :
 let xs:=bindRecovery old rs in positioned old (after (plan old 0 xs)) rs xs.
Proof.
 intros xs pre r post E. pose proof (proj1 (same_occurrences old rs)) as H.
 fold xs in H. rewrite E in H.
 destruct (matching_input _ _ _ _ H) as [l [i [t [D [L [G _]]]]]].
 exists l,i,t. split;[exact D|]. split;[exact L|]. split;[exact G|].
 rewrite D,decomposition. apply copy_exact.
Qed.

Theorem publish cap ceiling repair obs ticket doc rs rich :
 let old:=content doc in let xs:=bindRecovery old rs in let p:=plan old 0 xs in
 let dest:=whole (after p) rich (endingBasis doc) in
 soundRoot doc -> SourceCallProgram.hasLegacyFooter old=false ->
 NoteOrder.History old (NoteOrder.notes rs) -> NoteOrder.live ticket rs ->
 length old<=cap -> peak p<=cap ->
 unchanged ticket (atStart obs) -> unchanged ticket (atSwap obs) ->
 publishGaps cap ceiling repair obs ticket doc xs rich=Some (replaceRoot ceiling ticket dest) /\
 soundRoot dest /\ length (content dest)<=cap /\
 positioned old (content dest) rs xs /\
 (forall i,i<length old ->kept xs i ->
   exists j,relocate p i=Some j /\ j<length (content dest) /\ get (content dest) j=get old i) /\
 (forall read,SeamReparse.Reparsed read (content dest)).
Proof.
 intros old xs p dest D N H T L U X Y.
 pose proof (NoteOrder.derived_grants old ticket rs H T) as A.
 split;[exact (publication cap ceiling repair obs ticket doc xs rich D N A L U X Y)|].
 split;[reflexivity|]. split;[exact (trans (peak_dest p) U)|].
 split;[apply exact_positions|]. split;[exact (untouched old ticket xs A)|].
 intro read. exact (SeamReparse.rebuilt read (content dest)).
Qed.
Print Assumptions publish.
Print Assumptions exact_positions.
