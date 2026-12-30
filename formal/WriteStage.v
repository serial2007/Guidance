(* The range hints are arbitrary. A successful stage must assemble both
   representations of exactly the caller's proposed text. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations Native NativeEdit Pieces IndexedRows
 Lifetime Reload GrantProgram Proposal SourceCall SourceCallProgram PlanProgram
 WriteState WriteExec WriteCommit.
Definition exactStage t b := output b=t /\ tree b=t.

Lemma several cap old t gs ds b :
 multiStage cap old t gs ds=Some b -> exactStage t b.
Proof.
 unfold multiStage. destruct (andb _ _);[|discriminate].
 destruct (stageRanges _ _ _ _ _ _ _) as [out|] eqn:S;[|discriminate].
 destruct (privatePieces _ _ _ _ _ _) as [root|] eqn:B;[|discriminate].
 intro H. injection H as H. subst b. split.
 - exact (proj1 (@one_authority _ _ _ _ _ S)).
 - exact (@piece_agreement cap old t _ ds 0 0 out root S B).
Qed.
Lemma one cap old t g b :
 singleStage cap old t g=Some b -> exactStage t b.
Proof.
 unfold singleStage. destruct (proposeOne _ _ _ _) eqn:S;[|discriminate].
 destruct (pieceAllowed _ _ _ _ _);[|discriminate].
 intro H. injection H as H. subst b. exact (@single_agreement _ _ _ _ _ S).
Qed.
Theorem stage_exact cap tx mapped n gs ranges diff t b :
 privateTree tx=content (WriteState.basis tx) ->
 doStage cap tx mapped n gs ranges diff t=Some b ->
 valid tx=true /\ staged tx=false /\ exactStage t b.
Proof.
 intro T. unfold doStage,stageProposal,sameUnits.
 destruct (staged tx);[discriminate|].
 destruct (andb (negb mapped) _);[discriminate|].
 cbn [negb andb orb]. destruct (sameText _ _) as [E|].
 - destruct (valid tx);[|discriminate]. intro H. injection H as H. subst b.
   repeat split;cbn;congruence.
 - destruct (valid tx);[|discriminate]. destruct (empty gs);[discriminate|].
   cbn [negb orb]. intro H. split;[reflexivity|]. split;[reflexivity|].
   destruct (Nat.ltb _ _);[eapply several;eassumption|].
   destruct gs as [|g [|h rest]]; [eapply several|eapply one|eapply several];eassumption.
Qed.
Theorem mapped_exact cap tx mapped n gs raw hints diff t b :
 privateTree tx=content (WriteState.basis tx) ->
 doStageMapped cap tx mapped n gs raw hints diff t=Some b ->
 valid tx=true /\ staged tx=false /\ exactStage t b.
Proof. exact (stage_exact cap tx mapped n gs (chooseRanges mapped raw hints) diff t b). Qed.

Theorem stage_commit cap limit repair r ticket d mapped n gs raw hints diff t b rich :
 soundRoot d -> preservesTree repair ->
 doStageMapped cap (touch ticket d) mapped n gs raw hints diff t=Some b ->
 let tx:=sealed ticket d b in
 exactStage t b /\ doCommit limit repair r tx rich=commitSpec limit repair r tx rich.
Proof.
 intros D P H tx.
 destruct (mapped_exact cap (touch ticket d) mapped n gs raw hints diff t b D H) as [_ [_ B]].
 split;[exact B|]. apply commit_exact;[exact P|].
 intros v V. unfold tx in *. rewrite sealed_ready in V. injection V as V.
 cbn [sealed privateTree]. destruct B. congruence.
Qed.

Theorem projection_iff tx live n plan base value encode next prior :
 doApplyText tx live n plan base value encode=Project next prior <->
 n=length base /\ length value=added plan /\ prior=base /\
 next=splice base (position plan) (removed plan) value /\
 encode next=true /\ unchanged (issued tx) live.
Proof.
 unfold doApplyText. cbv zeta. split.
 - destruct (Nat.eqb n _) eqn:N;[|discriminate].
   destruct (Nat.eqb (length value) (added plan)) eqn:L;[|discriminate].
   destruct (encode (splice base (position plan) (removed plan) value)) eqn:E;[|discriminate].
   destruct (isCurrent _ _ _ _) eqn:C;[|discriminate].
   intro H. injection H as H J. subst next prior. apply current_iff in C.
   repeat split;auto using eqb_true;tauto.
 - intros [-> [L [-> [-> [E U]]]]].
   assert (C:isCurrent tx true true live=true) by (apply current_iff;auto).
   now rewrite L,!self_equal,E,C.
Qed.
Print Assumptions stage_exact.
Print Assumptions mapped_exact.
Print Assumptions stage_commit.
Print Assumptions projection_iff.
