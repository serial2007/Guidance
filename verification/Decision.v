(* Comparator recovery follows only the caller selected by advance.
   The compiled decision slice is acyclic. More than one eligible
   occurrence is a failure to bind the operand. *)
Require Export Boundary.
Lemma selectedHistory f xs x:
 member x (selectStates f xs)<->member x xs /\ f x=true.
Proof.
 induction xs as [|a xs IH];[cbn;tauto|].
 cbn [selectStates]. destruct (f a) eqn:A;cbn [member];destruct IH;
 split;intro K;intuition congruence.
Qed.
Lemma exactVisit where_ xs s:
 visit where_ xs=Some s <->
 selectStates (fun t=>I.eqb (pc t) where_) xs=s::[].
Proof.
 unfold visit. destruct (selectStates _ _) as [|a [|b rest]];split;congruence.
Qed.
Theorem localDecision vm owner site xs result:
 decision vm site (directHistory vm owner xs)=Some result->
 exists op s,fetch vm owner=Some op /\ member s xs /\ matchesActivation op s=true /\
 I.eqb (pc s) site=true /\
 selectStates (fun u=>I.eqb (pc u) site) (selectStates (matchesActivation op) xs)=s::[].
Proof.
 unfold decision,directHistory. destruct (fetch vm owner) as [op|] eqn:F;[|discriminate].
 destruct (visit site _) as [s|] eqn:J;[|discriminate].
 apply exactVisit in J. intros _.
 assert (V:member s (selectStates (fun u=>I.eqb (pc u) site)
         (selectStates (matchesActivation op) xs))).
 { rewrite J. now left. }
 apply selectedHistory in V. destruct V as [V A]. apply selectedHistory in V.
 exists op,s;tauto.
Qed.

Definition LocalRead p owner hist site b :=
 decision p site (directHistory p owner hist)=Some b /\
 exists op s,fetch p owner=Some op /\ member s hist /\ matchesActivation op s=true /\
 I.eqb (pc s) site=true /\
 selectStates (fun u=>I.eqb (pc u) site) (selectStates (matchesActivation op) hist)=s::[].
Inductive Decisions p owner hist : Expression->bool->Prop :=
 | constant b:Decisions p owner hist (valueOf b) b
 | returnedAt site b:LocalRead p owner hist site b->
   Decisions p owner hist (readAtPC site) b
 | branchAt site yes no b result:
   LocalRead p owner hist site b->
   Decisions p owner hist (if b then yes else no) result->
   Decisions p owner hist (branch site yes no) result.
Lemma reflected p owner hist expr:forall result,
 runExpr p expr (directHistory p owner hist)=Some result->
 Decisions p owner hist expr result.
Proof.
 induction expr as [b|site|site y Y n N];intros r H;cbn [runExpr] in H.
 - inversion H;constructor.
 - apply returnedAt. split;[exact H|eapply localDecision;exact H].
 - destruct (decision _ _ _) as [b|] eqn:E;[|discriminate].
   eapply branchAt with (b:=b);[split;[exact E|eapply localDecision;exact E]|]. destruct b;auto.
Qed.
Theorem bound_decision p plan abi D dec ids (fixed:fixedSource p plan abi D dec ids) d e:
 (forall k,member k ids->caseAt p plan abi D dec k d e)->
 let a:=receiptOf (project abi e) in
 exists before after,
 advance p (prefix plan) (start a)=Some before /\
 advance p (suffix plan) before=Some after /\
 finish p after=Some true /\
 Decisions p (pc (now before)) (past after) (cone plan) true.
Proof.
 intro K. destruct (projection_closes _ _ _ _ _ _ fixed d e K) as [_ [C _]].
 cbn zeta. pose proof (model_sufficient p plan D dec
   (keys (chainProof p plan D dec d (receiptOf (project abi e)) (nativeBinding plan (project abi e))))) as X.
 clear X.
 unfold chainProof,relay in C. apply parts in C. destruct C as [Q _].
 unfold proofPlan in Q.
 destruct (chain_inv _ _ _ _ _ _ Q) as [before [L M]].
 destruct (guard_inv _ _ _ M) as [_ U].
 destruct (chain_inv _ _ _ _ _ _ U) as [after [R H]].
 repeat match type of H with
 | satisfies (frontier (guard _ _ _))=>apply guard_inv in H;destruct H as [? H]
 end.
 exists before,after. split;[exact L|]. split;[exact R|].
 pose proof (accepted _ _ _ _ _ H) as W.
 split;[eapply joined;eassumption|now apply reflected].
Qed.
Print Assumptions bound_decision.
