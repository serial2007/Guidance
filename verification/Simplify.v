Require Import Opening NativeCodec Generated.

Lemma compared_result:handoffToConsumer image callPlan.
Proof.
 split;[vm_compute;reflexivity|].
 let read:=eval vm_compute in (comparator image callPlan) in
 lazymatch read with
 | Some ?i=>exists i;do 2 eexists;split;reflexivity
 end.
Qed.

Ltac step_path :=
 first [reflexivity |
    simple apply reached_one;[assumption|step_path]].
Ltac cut_guards :=
 repeat lazymatch goal with
 | |-restricted _ _=>intro
 end.
Ltac discharge_inferred :=
 cut_guards;
 lazymatch goal with
 | H:present (readBinding ?p ?sch ?c)=true,
   G:matchInput ?p ?sch _ ?dec ?d ?a=true |- _ =>
   refine (identicalRead p sch compared_result dec d a c _ H G);
   cbn [prefix callPlan];step_path
 end.

Ltac partition_leaves :=
 lazymatch goal with
 | |-Review []=>exact finished
 | |-Review ((?k,?P)::?tail)=>
    first [refine (establish k P _ _);[solve [discharge_inferred]|]|refine (postpone _ _)];
    partition_leaves
 end.
Section Reduce.
Variable D:Type.
Variable dec:forall a b:D,{a=b}+{a<>b}.
Variable original:D.
Variable physical:InvocationPair D.
Definition summary:Review (frontier (sourceProof image callPlan abi D dec original physical)).
Proof.
 let leaves:=eval lazy beta iota zeta delta
 [frontier keys sourceProof requireEvidence gateList windowsFor windows obligationsAt portsMatch extend
  chainProof preimage transportLeft proofPlan chain combine pending guard under map app fst snd
  normalize solved branching relay reflectCheck reduceEquality arity Nat.add
  Datatypes.length observation callPlan cone prefix suffix trace inspected frozen reopened]
 in (frontier (sourceProof image callPlan abi D dec original physical)) in
 change (Review leaves);partition_leaves.
Defined.
Definition discharged:=map (@fst nat Prop) (established summary).
Definition remaining:=map (@fst nat Prop) (openLeaves summary).
Theorem original_coverage:
 satisfies (openLeaves summary)<->satisfies (frontier (sourceProof image callPlan abi D dec original physical)).
Proof. apply faithful_review. Qed.
End Reduce.
Section FixedSet.
Variable D:Type.
Variable dec:forall a b:D,{a=b}+{a<>b}.
Variable original:D.
Variable physical:InvocationPair D.
Definition residualIds:=Eval lazy in (remaining D dec original physical).
Definition provenIds:=Eval lazy in (discharged D dec original physical).
End FixedSet.
Theorem survives D dec d e k:~G D dec k d e->member k residualIds.
Proof.
 intro N. destruct (memberDec k residualIds) as [K|K];[exact K|].
 exfalso. apply N. refine (complete_remaining _ (summary D dec d (project abi e)) k _).
 intros P M. exfalso. apply K. change (member k (remaining D dec d (project abi e))).
 exact (named _ k P M).
Qed.
Definition openDecision D dec d e:=
 reviewedCheck _ (summary D dec d (project abi e))
    (inspect (sourceProof image callPlan abi D dec d (project abi e))).
Set Printing Width 50000000.
Set Printing Depth 10000.
Eval lazy in (provenIds,residualIds).
Print Assumptions survives.

(* Instantiating the free context is a separate operation, after
   extraction. For an actual object at the ingress, the argument is
   introduced by the lookup itself. Absence still goes through the full
   diagnostics. No equality for the external goal is assumed. *)
Ltac apply_lookup :=
 cut_guards;
 lazymatch goal with
 | |-bindValue ?dec (Some ?x) (Some ?x)=true=>
    unfold bindValue,same;destruct (dec x x);congruence
 end.
Ltac specialize_source :=
 lazymatch goal with
 | |-Review []=>exact finished
 | |-Review ((?k,?P)::?tail)=>
    first [refine (establish k P _ _);[solve [apply_lookup]|]|refine (postpone _ _)];
    specialize_source
 end.
Section Enter.
Variable D:Type.
Variable dec:forall a b:D,{a=b}+{a<>b}.
Variable a:InvocationPair D.
Definition inputForms d:=openLeaves (summary D dec d a).
(* Abstract only the physical call operand after beta reduction. The
   generated expression is checked by definitional equality below. *)
Variable d:D.
Definition substitute:option D->list Formula.
Proof.
 let leaves:=eval lazy beta iota zeta delta
    [inputForms openLeaves summary postpone establish finished] in (inputForms d) in
 let lifted:=eval pattern (nativeInput abi a) in leaves in
 lazymatch lifted with ?body (nativeInput abi a)=>exact body end.
Defined.
Definition specialized:Review (substitute (Some d)).
Proof. unfold substitute. specialize_source. Defined.
Definition ingressIds:=Eval lazy in map (@fst nat Prop) (openLeaves specialized).
Definition ingressDone:=Eval lazy in map (@fst nat Prop) (established specialized).
End Enter.
Eval lazy in ingressDone.
Definition ingressCases D dec (e:Execution D):Prop:=
 match physicalEntry D e with
 | Some x=>(exists k,member k ingressIds /\ ~G D dec k x e) \/
            (forall k,member k ids->G D dec k x e)
 | None=>forall x,exists k,member k residualIds /\ ~G D dec k x e end.
Theorem entryScope D dec (e:Execution D):ingressCases D dec e.
Proof.
 unfold ingressCases. destruct (physicalEntry D e) as [x|] eqn:I.
 - pose (a:=project abi e). pose (r:=specialized D dec a x).
   pose proof (openDecision D dec x e) as C.
   change (Checked (substitute D dec a x (physicalEntry D e))) in C.
   rewrite I in C. destruct (reviewedCheck _ r C) as [A|k [P [M N]]].
   + right. pose proof (proj1 (faithful_review _ r) A) as K.
     unfold r in K. change (satisfies (substitute D dec a x (Some x))) in K.
     rewrite <-I in K. intros k _ Q L.
     exact ((proj1 (original_coverage D dec x a) K) k Q L).
   + left. exists k. split;[exact (named _ _ _ M)|].
     intro H. apply N,(H P). apply (coversAll (summary D dec x a)).
     left. change (member (k,P) (substitute D dec a x (physicalEntry D e))).
     rewrite I. apply (coversAll r). now left.
 - intro x. destruct (cover_all D dec x e) as [k [_ F]].
   { intros [H _]. unfold physicalEntry in I;congruence. }
   exists k. exact (conj (survives _ _ _ _ _ F) F).
Qed.
Print Assumptions entryScope.
