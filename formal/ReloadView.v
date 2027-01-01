(* External refresh and source-page reuse consume the same validated
   edit intervals. The old frontiers, not a substring search in the new
   page, determine the position of every surviving unit. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor Native NativeEdit Rank Balance
 Bridge Selection Damage Restriction Reload IndexedRows Pieces ColumnProgram ReloadProgram.
Require SwitchMapping ReloadKernel.

Theorem skip_exact owner loading listing dirty editing file mode unspecified ending rich wire :
 unchanged owner loading listing dirty editing file mode unspecified ending rich wire=true <->
 owner=true /\ loading=false /\ listing=false /\ dirty=false /\ editing=false /\
 (file=false \/ mode=true) /\ (unspecified=true \/ ending=true) /\ rich=true /\ wire=true.
Proof.
 unfold unchanged,ReloadKernel.reuse.
 destruct owner;[|intuition discriminate].
 destruct loading;[intuition discriminate|].
 destruct listing;[intuition discriminate|].
 destruct dirty;[intuition discriminate|].
 destruct editing;[intuition discriminate|].
 destruct rich;[|intuition discriminate]. cbn [andb negb orb].
 destruct file,mode,unspecified,ending,wire;intuition discriminate.
Qed.
Theorem no_jump old ds base a p e exact lane :
 move old old ds base a p e=(a,p,e) /\ reveal false exact lane=false /\ reveal true true true=false.
Proof. unfold move. destruct (sameText old old);[repeat split|contradiction]. Qed.

Lemma certified old new ds:forall x y live out allowed,
 applyDeltas old new allowed ds x y live=Some out ->
 exists groups,verify old new ds x y=Some groups.
Proof.
 induction ds as [|[[[[a b] n] k]|] ds IH];intros x y live out allowed;cbn [verify applyDeltas];try discriminate.
 - destruct (sameText _ _);[eauto|discriminate].
 - destruct (acceptsDelta _ _ _ _ _ _ _ _);[|discriminate].
   destruct (sameText _ _);[|discriminate].
   assert (K:forall l,applyDeltas old new allowed ds (a+n) (b+k) l=Some out ->
       exists groups,verify old new ds (a+n) (b+k)=Some groups) by (intros;eapply IH;eauto).
   destruct (sameText _ _);[|destruct (allowed _ _ _ _);[|discriminate]];
   intro E;destruct (K _ E) as [groups V];rewrite V;eauto.
Qed.
Lemma projection old new ds :
 valid old new ds=true -> exists groups,verify old new ds 0 0=Some groups.
Proof.
 unfold valid. destruct (applyDeltas _ _ _ _ _ _ _) eqn:E;[|discriminate].
 intros _. eapply certified;exact E.
Qed.
Lemma left_bound p a z f e :
 ReloadKernel.left p a z f e=true -> p<=a.
Proof.
 unfold ReloadKernel.left. destruct (Nat.ltb p a) eqn:B;[intros;apply SwitchMapping.not_after,B|].
 destruct (Nat.eqb p a) eqn:A;[apply eqb_true in A;subst;intros;apply le_n|discriminate].
Qed.
Lemma left_before p a z f e :
 p<a -> ReloadKernel.left p a z f e=true.
Proof. intro H. unfold ReloadKernel.left,Nat.ltb. now rewrite (proj1 (le_bool _ _) H). Qed.
Lemma inside old new ds : forall x y groups p f,
 x<=length old -> y<=length new -> verify old new ds x y=Some groups ->
 x<=p -> p<=length old -> y<=point ds (length old) p f x y /\ point ds (length old) p f x y<=length new.
Proof.
 induction ds as [|[[[[a b] n] k]|] ds IH];intros x y groups p f X Y;[| |discriminate].
 - exact (SwitchMapping.walk_inside old new [] x y groups p X Y).
 - cbn [verify point]. destruct (acceptsDelta _ _ _ _ _ _ _ _) eqn:D;[|discriminate].
   destruct (sameText _ _);[|discriminate].
   destruct (verify _ _ _ _ _) as [more|] eqn:T;[|discriminate].
   intros _ L P. destruct (SwitchMapping.delta_bounds _ _ _ _ _ _ _ _ D) as [A [B [O [N E]]]].
   destruct (ReloadKernel.left _ _ _ _ _) eqn:Q.
   + split;[apply plus_left|]. apply left_bound in Q.
     exact (trans (SwitchMapping.kept_limit _ _ _ _ _ B E Q) (trans (plus_left _ k) N)).
   + destruct (Nat.ltb p (a+n)) eqn:R.
     * split;[exact (trans B (plus_left _ _))|].
       exact (trans (plus_both (le_n b) (proj1 (SwitchMapping.bound_spec (p-a) k))) N).
     * apply less_true,le_bool in R. destruct (IH _ _ _ _ f O N T R P) as [F G].
       split;[exact (trans B (trans (plus_left _ _) F))|exact G].
Qed.
Lemma order old new ds : forall x y groups p q f g,
 x<=length old -> y<=length new -> verify old new ds x y=Some groups ->
 x<=p -> p<q -> q<=length old -> point ds (length old) p f x y<=point ds (length old) q g x y.
Proof.
 induction ds as [|[[[[a b] n] k]|] ds IH];intros x y groups p q f g X Y;[| |discriminate].
 - cbn [point]. intros _ _ P _. apply plus_both;[apply le_n|]. apply SwitchMapping.monotone_minus.
   exact (trans (le_S _ _ (le_n _)) P).
 - cbn [verify point]. destruct (acceptsDelta _ _ _ _ _ _ _ _) eqn:D;[|discriminate].
   destruct (sameText _ _);[|discriminate].
   destruct (verify _ _ _ _ _) as [more|] eqn:T;[|discriminate].
   intros _ L P Q. destruct (SwitchMapping.delta_bounds _ _ _ _ _ _ _ _ D) as [A [B [O [N E]]]].
   assert (U:p<=q) by exact (trans (le_S _ _ (le_n _)) P).
   destruct (ReloadKernel.left q _ _ _ _) eqn:qa.
   + apply left_bound in qa. rewrite left_before by exact (trans P qa).
     exact (plus_both (le_n y) (SwitchMapping.monotone_minus _ _ _ U)).
   + destruct (Nat.ltb q (a+n)) eqn:qt.
     * destruct (ReloadKernel.left p _ _ _ _) eqn:pa.
       -- apply left_bound in pa. exact (trans (SwitchMapping.kept_limit _ _ _ _ _ B E pa) (plus_left _ _)).
       -- apply le_bool in qt. unfold Nat.ltb. rewrite (proj1 (le_bool _ _) (trans (le_n_S _ _ U) qt)).
          exact (plus_both (le_n b) (SwitchMapping.bound_mono _ _ k (SwitchMapping.monotone_minus _ _ _ U))).
     * apply less_true,le_bool in qt.
       pose proof (proj1 (inside old new ds _ _ _ _ g O N T qt Q)) as W.
       destruct (ReloadKernel.left p _ _ _ _) eqn:pa.
       -- apply left_bound in pa. exact (trans (SwitchMapping.kept_limit _ _ _ _ _ B E pa) (trans (plus_left _ k) W)).
       -- destruct (Nat.ltb p (a+n)) eqn:pt.
          ++ exact (trans (plus_both (le_n b) (proj1 (SwitchMapping.bound_spec (p-a) k))) W).
          ++ apply less_true,le_bool in pt. exact (IH _ _ _ _ _ f g O N T pt P Q).
Qed.

Lemma safe_snap s q :snap s q<=q /\ splitPair s (snap s q)=false.
Proof.
 unfold snap. destruct (splitPair s q) eqn:E;[|auto using le_n].
 split;[apply SwitchMapping.sub_bound|].
 destruct (splitPair s (q-1)) eqn:P;[|reflexivity].
 unfold splitPair in E,P. apply andb_iff in E as [E _]. apply andb_iff in E as [_ A].
 apply andb_iff in P as [_ B]. unfold high in A. unfold low in B.
 apply andb_iff in A as [_ A]. apply andb_iff in B as [B _].
 now rewrite (less_false _ _ B) in A.
Qed.
Lemma snap_order s p q:p<=q -> snap s p<=snap s q.
Proof.
 intro B. inversion B;[apply le_n|].
 eapply trans;[apply safe_snap|]. unfold snap.
 destruct (splitPair _ _);[destruct m;assumption|apply le_S;assumption].
Qed.
Lemma fallback p n: Nat.min p n<=n.
Proof. revert n. induction p;intros [|n];cbn;auto using le_0_n,le_n,le_n_S. Qed.
Lemma cap_order p q n:p<=q -> Nat.min p n<=Nat.min q n.
Proof. revert q n. induction p;intros [|q] [|n] L;cbn;auto using le_n,le_0_n;try solve [inversion L].
 all:apply le_n_S,IHp;apply le_S_n,L.
Qed.
Theorem in_view old new ds base p f:p<=length old ->
 exists q,relocate old new ds base (base+p) f=base+q /\ q<=length new /\ splitPair new q=false.
Proof.
 intro P. unfold relocate,ReloadKernel.beforeCursor. rewrite not_beyond_start,sub_plus.
 rewrite (less_false _ _ (proj1 (le_bool _ _) P)).
 destruct (valid _ _ _) eqn:V;eexists;split;try reflexivity;
 split;try apply safe_snap;eapply trans;[apply safe_snap| |apply safe_snap|apply fallback].
 destruct (projection _ _ _ V) as [bands E].
 exact (proj2 (inside _ _ _ 0 0 bands p f (le_0_n _) (le_0_n _) E (le_0_n _) P)).
Qed.
Theorem increasing old new ds base p q f g :
 p<q -> q<=length old ->
 relocate old new ds base (base+p) f <= relocate old new ds base (base+q) g.
Proof.
 intros P Q. pose proof (trans (le_S _ _ (le_n _)) P) as U.
 unfold relocate,ReloadKernel.beforeCursor. rewrite !not_beyond_start,!sub_plus.
 rewrite (less_false _ _ (proj1 (le_bool _ _) Q)),(less_false _ _ (proj1 (le_bool _ _) (trans U Q))).
 apply plus_both;[apply le_n|apply snap_order]. destruct (valid _ _ _) eqn:V;[|apply cap_order,U].
 destruct (projection _ _ _ V) as [groups E]. exact (order _ _ _ 0 0 groups p q f g
   (le_0_n _) (le_0_n _) E (le_0_n _) P Q).
Qed.
Theorem direction old new ds base a b edge :
 a<=length old -> b<=length old ->
 let '(i,j,_):=move old new ds base (base+a) (base+b) edge in
 (a<=b -> i<=j) /\ (b<=a -> j<=i).
Proof.
 intros A B. unfold move. destruct (sameText old new);[split;intro;apply plus_both;auto using le_n|].
 split;intro L;inversion L;subst;try apply le_n;apply increasing;auto using le_n.
 all:apply le_n_S;assumption.
Qed.
Lemma past_edge p a n f size :a+n<=p -> p<size ->
 ReloadKernel.left p a (Nat.eqb n 0) f (Nat.eqb p size)=true -> f=false /\ p=a /\ n=0.
Proof.
 intros A B. unfold ReloadKernel.left. assert (C:a<=p) by exact (trans (plus_left _ _) A).
 rewrite (less_false _ _ (proj1 (le_bool _ _) C)). cbn [orb].
 intro E. apply andb_iff in E as [E F]. apply andb_iff in E as [G H]. apply eqb_true in G,H.
 split;[|auto]. destruct f;[|reflexivity]. cbn [orb negb] in F.
 apply eqb_true in F. subst. exact (False_rect _ (no_cycle B)).
Qed.
(* For every verified survivor, a following caret identifies the same
   occurrence. No uniqueness condition on a 48-character context. *)
Require ColumnBinding.
Theorem survivor old new ds :forall x y groups g j,
 x<=length old -> y<=length new -> verify old new ds x y=Some groups ->
 ColumnBinding.belongs g groups -> j<length (kept g) ->
 x<=oldAt g+j /\ oldAt g+j<length old /\
 point ds (length old) (oldAt g+j) true x y=newAt g+j.
Proof.
 induction ds as [|[[[[a b] n] k]|] ds IH];intros x y groups g j X Y;cbn [verify point];try discriminate.
 - destruct (sameText _ _);[|discriminate]. intros E G J. injection E as E. subst groups.
   inversion G;subst;[|match goal with H:ColumnBinding.belongs _ []|-_=>inversion H end].
   cbn [kept oldAt newAt] in *. rewrite (consumed _ _ (proj1 (le_bool _ _) X)) in J.
   rewrite sub_plus. split;[apply plus_left|]. split;[|reflexivity].
   pose proof (plus_both (le_n x) J) as H. rewrite <-plus_n_Sm,(split_order _ _ (proj1 (le_bool _ _) X)) in H. exact H.
 - destruct (acceptsDelta _ _ _ _ _ _ _ _) eqn:D;[|discriminate].
   destruct (sameText _ _);[|discriminate].
   destruct (verify _ _ _ _ _) as [more|] eqn:T;[|discriminate].
   intros U G J. injection U as U. subst groups.
   destruct (SwitchMapping.delta_bounds _ _ _ _ _ _ _ _ D) as [A [B [O [N E]]]].
   inversion G;subst.
   + cbn [kept oldAt newAt] in *. unfold selected in J.
     assert (L:Nat.leb (a-x) (length (skipn x old))=true).
     { rewrite (consumed _ _ (proj1 (le_bool _ _) X)). apply le_bool,SwitchMapping.monotone_minus.
       exact (trans (plus_left _ _) O). }
     rewrite (keep_length _ _ L) in J. pose proof (plus_both (le_n x) J) as H.
     rewrite <-plus_n_Sm,(split_order _ _ (proj1 (le_bool _ _) A)) in H.
     rewrite left_before by exact H. rewrite sub_plus. split;[apply plus_left|]. split;[|reflexivity].
     exact (trans H (trans (plus_left _ _) O)).
   + destruct (IH _ _ _ g j O N T ltac:(assumption) J) as [L [P Q]].
     split;[exact (trans A (trans (plus_left _ _) L))|]. split;[exact P|].
     destruct (ReloadKernel.left _ _ _ _ _) eqn:R.
     * apply (past_edge _ _ _ _ _ L P) in R as [F _]. discriminate.
     * now rewrite (less_false _ _ (proj1 (le_bool _ _) L)).
Qed.
Print Assumptions skip_exact.
Print Assumptions no_jump.
Print Assumptions in_view.
Print Assumptions direction.
Print Assumptions survivor.

(* A successful sharing decision cannot require a separate alignment
   premise for the corresponding raw cursor. The virtual validation pass
   is the same visitChanges loop with an always-accepting consumer. *)
Lemma permitted old new ds:forall x y live out allowed,
 applyDeltas old new allowed ds x y live=Some out ->
 applyDeltas old new (fun _ _ _ _=>true) ds x y live=Some out.
Proof.
 induction ds as [|[[[[a b] n] k]|] ds IH];intros x y live out allowed;
 cbn [applyDeltas];try discriminate;try tauto.
 destruct (acceptsDelta _ _ _ _ _ _ _ _);[|discriminate].
 destruct (sameText _ _);[|discriminate]. destruct (sameText _ _);
 [|destruct (allowed _ _ _ _);[|discriminate]];intros;eapply IH;eauto.
Qed.
Theorem reuse_and_place cap old new allowed ds output base :
 nativeBatchUpdate cap old new allowed ds old=Some output ->
 output=new /\ exists groups,verify old new ds 0 0=Some groups /\
 forall g j, ColumnBinding.belongs g groups -> j<length (kept g) ->
 relocate old new ds base (base+(oldAt g+j)) true=base+snap new (newAt g+j).
Proof.
 intro H. split;[exact (@successful_reuse _ _ _ _ _ _ H)|].
 unfold nativeBatchUpdate in H. destruct (andb _ _) eqn:L;[|discriminate].
 assert (D:valid old new ds=true) by (unfold valid;rewrite (permitted _ _ _ _ _ _ _ _ H);reflexivity).
 destruct (projection _ _ _ D) as [groups E]. exists groups. split;[exact E|].
 intros g j G J. destruct (survivor _ _ _ _ _ _ _ _ (le_0_n _) (le_0_n _) E G J) as [_ [I P]].
 unfold relocate,ReloadKernel.beforeCursor. rewrite not_beyond_start,sub_plus,D,P.
 rewrite (less_false _ _ (proj1 (le_bool _ _) (trans (le_S _ _ (le_n _)) I))). reflexivity.
Qed.
Theorem wings old new ds base i j affinity :
 i<base -> 0<j ->
 relocate old new ds base i affinity=i /\
 relocate old new ds base (base+(length old+j)) affinity=base+length new+j.
Proof.
 intros I J. unfold relocate,ReloadKernel.beforeCursor,Nat.ltb.
 rewrite (proj1 (le_bool _ _) I),sub_plus. pose proof (not_beyond_start base (length old+j)) as E. unfold Nat.ltb in E. rewrite E.
 assert (P:S (length old)<=length old+j) by (destruct j;[inversion J|rewrite <-plus_n_Sm;apply le_n_S,plus_left]).
 now rewrite (proj1 (le_bool _ _) P),sub_plus.
Qed.
Print Assumptions reuse_and_place.
Print Assumptions wings.
