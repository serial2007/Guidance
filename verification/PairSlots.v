Require Import Contact Activation Freeze Opening NativeCodec Generated Capture Routing.
Definition ComparisonFrame s i:=
 directCall i=true /\ x i=calleeStart capturedMode /\
 forall t words,Semantics.call s i=Next t->
 observedArguments image t=Some words->
 exists receiver l r,words=receiver::l::r::[] /\ operandData s i=Some (l,r).
Lemma comparison_arguments s:exists i,
 fetch image (comparisonPC (prefix callPlan))=Some i /\ ComparisonFrame s i.
Proof.
 let code:=eval vm_compute in (fetch image (comparisonPC (prefix callPlan))) in
 lazymatch code with Some ?op=>exists op end.
 split;[vm_compute;reflexivity|]. split;[reflexivity|]. split;[vm_compute;reflexivity|].
 intros t words K W.
 unfold Semantics.call in K. cbn [args arguments] in K.
 repeat match type of K with
 | context [operand ?g ?r ?a]=>destruct (operand g r a) eqn:?;[|discriminate]
 end.
 injection K as <-. unfold observedArguments in W. cbn [pc x] in W.
 match type of W with
 | context [coordinatesAt ?ch ?loc] =>
   let key:=eval vm_compute in (coordinatesAt ch loc) in
   change (coordinatesAt ch loc) with key in W
 end.
 match type of W with
 | context [resultOperand ?p ?loc] =>
   let key:=eval vm_compute in (resultOperand p loc) in
   change (resultOperand p loc) with key in W
 end.
 cbn [active regs beginFrame vectorAt lookup I.eqb I.add] in W.
 repeat match type of W with
 | context [if ?f then _ else _]=>destruct f eqn:?;try discriminate
 end.
 injection W as <-. do 3 eexists. split;[reflexivity|].
 unfold operandData,scalar. cbv zeta;cbn [args].
 repeat match goal with
 | H:operand _ _ _=Some _|-_=>rewrite H;clear H
 | H:defined _=true|-_=>rewrite H;clear H end.
 reflexivity.
Qed.
Definition AtCall records n (l r:Z) :=
 exists pre self caller post,
 Datatypes.length pre=n /\
 records=pre++(compareSite measuredSites,caller)::(small (calleeStart capturedMode),self::l::r::[])::post.
Lemma comparison_words {D} (xs:list (Step D)) b (a:Run D) c:
 ABITrace.RecordAt image xs b (start a)->
 advance image (prefix callPlan) (start a)=Some c->
 exists i l r,
 comparator image callPlan=Some i /\ operandData (now c) i=Some (l,r) /\
 AtCall (map ABITrace.mark xs) (Datatypes.length (past c)) l r.
Proof.
 intros H E. pose proof (ABITrace.through_anchors _ _ _ _ _ _ H E) as A.
 destruct (Origin.exact_origin _ _ E) as
  [u [v [w [z [_ [_ [_ [_ [_ [_ [_ [Here _]]]]]]]]]]]].
 destruct (comparison_arguments (now c)) as [op [K [D_ [Dest V]]]].
 assert (F:fetch image (pc (now c))=Some op) by now rewrite Here.
 destruct (ABITrace.follows_call _ _ _ _ _ A F D_) as
    [pre [start_ [words [post [s [Tape [Len [Call Args]]]]]]]].
 destruct (V s words Call Args) as [self [l [r [W L]]]].
 exists op,l,r. split;[exact K|]. split;[exact L|].
 exists pre,self,start_,post. split;[exact Len|]. now rewrite Tape,W,Here,Dest.
Qed.
