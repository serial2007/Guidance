(* Inversion for arbitrary ordered, disjoint replacements. No schedule,
   inverse, new positions, or expected output is supplied by the caller.
   Reconstruct the untouched gaps from the admission tests themselves. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations NativeEdit Rank Balance StringEditor Restriction
 GridCommand GridHistory RefHistoryProgram RefHistory Transfer Kernel SeriesProgram.
Set Implicit Arguments.

Lemma count_gap a b : a<=b -> a+(b-a)=b.
Proof.
 revert b. induction a as [|a IH];intros [|b] H;try reflexivity.
 - inversion H.
 - cbn. f_equal. now apply IH,le_S_n.
Qed.
Lemma strip_base a b c : a+b<=a+c -> b<=c.
Proof. induction a;intro H;[exact H|now apply IHa,le_S_n]. Qed.
Lemma bounds_ok n i a b ok :
 canReplace n i a b ok=true <-> a<>0 /\ b<>0 /\ i+b<=n /\ ok=true.
Proof.
 unfold canReplace. destruct (Nat.eqb a 0) eqn:A.
 { apply eqb_true in A. subst. split;[discriminate|intros [N _];contradiction]. }
 destruct (Nat.eqb b 0) eqn:B.
 { apply eqb_true in B. subst. split;[discriminate|intros [_ [N _]];contradiction]. }
 assert (U:a<>0) by (intro H;subst a;discriminate).
 assert (V:b<>0) by (intro H;subst b;discriminate).
 cbn [orb]. destruct (Nat.ltb n (i+b)) eqn:L.
 - split;[discriminate|]. intros [_ [_ [W _]]]. apply le_bool,less_false in W. congruence.
 - apply less_true in L. apply le_bool in L. intuition.
Qed.

Section Family.
Variable A:Type.
Implicit Types (doc:list A) (parts:list (Span A)) (permit:Span A->nat->bool).
Lemma admits n saved live (s:Span A) permit :
 let i:=rebased saved live (rank s) in
 rejectPart n saved live s permit=false <->
 saved<=rank s /\ length (prior s)<>0 /\ replacing s<>0 /\
 i+replacing s<=n /\ permit s i=true.
Proof.
 intro i. unfold rejectPart. fold i. cbn [orb].
 split.
 - destruct (Nat.ltb _ _) eqn:L;[discriminate|].
   destruct (Nat.leb _ _) eqn:R;[discriminate|].
   destruct (canReplace _ _ _ _ _) eqn:B;[|discriminate].
   intro. split;[apply le_bool,less_true,L|apply bounds_ok,B].
 - intros [H [X [Y [Z V]]]].
   apply le_bool,less_false in H. rewrite H.
   assert (L:i<n).
   { change (S i<=n). apply (trans (b:=i+replacing s));[|exact Z].
     rewrite (comm i). destruct (replacing s);[contradiction|apply le_n_S].
     rewrite comm. apply plus_left. }
   assert (R:Nat.leb n i=false) by (apply outside_bound,L).
   rewrite R. rewrite (proj2 (bounds_ok _ _ _ _ _) (conj X (conj Y (conj Z V)))). reflexivity.
Qed.

Fixpoint legalPlan (q:Schedule A) from to saved live permit : Prop :=
 match q with
 | End _=>True
 | Change g a b c more=>
   let x:=choose from a b c in let y:=choose to a b c in
   let i:=saved+length g in let j:=live+length g in
   length x<>0 /\ length y<>0 /\ permit (span i x (length y)) j=true /\
   legalPlan more from to (i+length x) (j+length y) permit
 end.

Theorem reconstruct parts : forall doc saved live permit,
 orderedParts (live+length doc) saved live parts permit=true ->
 exists q,doc=unitsAt Final q /\ parts=snapshot Old Final saved q /\
          legalPlan q Old Final saved live permit.
Proof.
 induction parts as [|s tail IH];intros doc base live permit E.
 - exists (End doc);now repeat split.
 - cbn [orderedParts] in E. destruct (rejectPart _ _ _ _ _) eqn:R;[discriminate|].
   apply admits in R. destruct R as [L [P [W [B V]]]].
   unfold rebased in B. rewrite <-assoc in B. apply strip_base in B.
   destruct (cut_at doc _ _ B) as [gap [current [rest [D [G C]]]]].
   assert (M:rank s=base+length gap) by (rewrite G; symmetry;apply count_gap,L).
   assert (T:rebased base live (rank s)=live+length gap) by (now unfold rebased;rewrite G).
   rewrite D,!length_app,assoc,assoc,C,<-T in E.
   destruct (IH rest _ _ _ E) as [q [U [K F]]].
   exists (RefHistory.Change gap (prior s) (prior s) current q).
   cbn [legalPlan unitsAt snapshot choose]. split;[now rewrite <-U|].
   rewrite <-M,<-T,C. split.
   + rewrite <-K. destruct s;reflexivity.
   + destruct s;auto.
Qed.

Theorem plan_ready (q:Schedule A) from to : forall saved live permit,
 legalPlan q from to saved live permit ->
 orderedParts (live+length (unitsAt to q)) saved live (snapshot from to saved q) permit=true.
Proof.
 induction q as [rest|g a b c tail IH];intros base live permit E;[reflexivity|].
 cbn [legalPlan] in E. destruct E as [X [Y [P Q]]].
 cbn [snapshot unitsAt orderedParts rank prior replacing]. rewrite !length_app,!assoc.
 rewrite (proj2 (admits _ _ _ _ _)).
 - rewrite rebase_gap. now apply IH.
 - cbn [rank prior replacing]. rewrite rebase_gap. split;[apply plus_left|].
   split;[exact X|]. split;[exact Y|]. split;[apply plus_left|exact P].
Qed.

Definition permissive (_:Span A) (_:nat):=true.
Lemma reverse_plan (q:Schedule A) from to : forall saved live permit,
 legalPlan q from to saved live permit -> legalPlan q to from live saved permissive.
Proof.
 induction q;intros s l f E;[exact I|].
 cbn [legalPlan] in *. destruct E as [H [J [_ T]]].
 split;[exact J|]. split;[exact H|]. split;[reflexivity|eapply IHq;exact T].
Qed.
Definition roundTrip doc parts :=
 let back:=captureInverse 0 0 parts doc in
 let restored:=replayParts parts doc in
 replayParts back restored=doc /\ captureInverse 0 0 back restored=parts /\
 orderedParts (length restored) 0 0 back permissive=true.
Theorem every_accepted doc parts permit :
 orderedParts (length doc) 0 0 parts permit=true ->
 roundTrip doc parts /\ exists q, doc=unitsAt Final q /\
 parts=snapshot Old Final 0 q /\ replayParts parts doc=unitsAt Old q /\
 captureInverse 0 0 parts doc=snapshot Final Old 0 q.
Proof.
 intro E. destruct (reconstruct parts doc 0 0 permit E) as [q [-> [-> L]]].
 pose proof (captured q Old Final [] 0) as I.
 pose proof (captured q Final Old [] 0) as J.
 pose proof (replay_exact q Old Final []) as U.
 pose proof (replay_exact q Final Old []) as R.
 cbn [app length] in I,J,U,R. split.
 - unfold roundTrip. rewrite I,U,J,R. repeat split.
   exact (plan_ready q Final Old 0 0 permissive (reverse_plan q Old Final 0 0 permit L)).
 - exists q. auto.
Qed.

Theorem rejected_atomic doc parts permit src dst :
 orderedParts (length doc) 0 0 parts permit=false ->
 dispatch doc permit (parts::src) dst=(false,doc,parts::src,dst).
Proof.
 destruct parts;[discriminate|]. intro H. unfold dispatch,nativeTransfer,attempt.
 change (historyStep false false) with true. now rewrite H.
Qed.
Theorem successful_inverse doc parts permit src dst :
 parts<>[] -> orderedParts (length doc) 0 0 parts permit=true ->
 let back:=captureInverse 0 0 parts doc in let restored:=replayParts parts doc in
 dispatch doc permit (parts::src) dst=(true,restored,src,back::dst) /\
 forall inverseOK,orderedParts (length restored) 0 0 back inverseOK=true ->
 dispatch restored inverseOK (back::dst) src=(true,doc,dst,parts::src).
Proof.
 intros N E back restored. pose proof (proj1 (every_accepted doc parts permit E)) as [R [I _]].
 fold back restored in R,I. split.
 - unfold dispatch,nativeTransfer. change (historyStep false false) with true.
   destruct parts;[contradiction|]. unfold attempt. now rewrite E.
 - intros F H. assert (M:back<>[]) by (unfold back;destruct parts;[contradiction|discriminate]).
   unfold dispatch,nativeTransfer. change (historyStep false false) with true.
   destruct back;[contradiction|]. unfold attempt. now rewrite H,R,I.
Qed.
End Family.
Print Assumptions reconstruct.
Print Assumptions every_accepted.
Print Assumptions rejected_atomic.
Print Assumptions successful_inverse.
