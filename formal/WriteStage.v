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
