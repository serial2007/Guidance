Require Import Capture.
(* Bind the pre-write reader, structure-return receiver and comparison
   to a single dynamic invocation, including arbitrary intervening calls. *)
Require Import Activation Opening Generated NativeCodec.
Module Origin.
Import ActivationFlow.
Ltac certify :=
 unfold region; eexists;split;[vm_compute;reflexivity|];
 intros k M;repeat destruct M as [M|M];try contradiction;subst k;reflexivity.
Lemma prefixShape:
 prefix callPlan=sampled callPlan++toAccess++publicationPC::fromPublication /\
 stages image callerExtent 0%uint63 (sampled callPlan) (inputPC callPlan) [] /\
 stages image callerExtent (inputPC callPlan) toAccess accessPC
     (inputReg callPlan::storageSlot::[]) /\
 ordinaryAccess image accessPC storageSlot compareLeft afterAccess /\
 I.eqb accessPC publicationPC=false /\ I.eqb compareLeft compareLeft=true /\
 I.eqb compareLeft (inputReg callPlan)=false /\
 region image callerExtent afterAccess publicationPC (compareLeft::inputReg callPlan::[]) /\
 stages image callerExtent publicationPC fromPublication (comparisonPC (prefix callPlan))
    (compareLeft::[]).
Proof.
 repeat first [reflexivity|solve [certify]|split|
   match goal with
   | |-ordinaryAccess _ _ _ _ _=>
     let i:=eval vm_compute in (fetch image accessPC) in
     lazymatch i with Some ?op=>exists op;repeat first [reflexivity|split|eexists] end
   end].
Qed.

Definition actualArgument pos n:=getArg (argumentsAt pos) (dataIndex pos n).
Definition atSlot k:=Some (arg 0%uint63 64%uint63 k 0%uint63).
Lemma origins:
 actualArgument (inputPC callPlan) originalArg=atSlot (inputReg callPlan) /\
 actualArgument publicationPC (documentArgument (writer abi))=atSlot (inputReg callPlan) /\
 actualArgument (inputPC callPlan) receiverArg=atSlot storageSlot /\
 actualArgument accessPC 0=atSlot storageSlot /\
 actualArgument (comparisonPC (prefix callPlan)) 1=atSlot compareLeft /\
 (match fetch image storagePC with Some i=>Some (opcode i,dst i)|_=>None end)=Some (Op_alloca,storageSlot).
Proof. vm_compute;repeat split. Qed.

Definition operandAt {D} (c:Cursor D) n:=
 let s:=now c in
 match actualArgument (pc s) n with
 | Some a=>operand (symbols s) (regs (active s)) a
 | None=>None end.
Definition atReg {D} (c:Cursor D) id:=lookup (regs (active (now c))) id.
Lemma recovered_operand {D} (c:Cursor D) n k:
 actualArgument (pc (now c)) n=atSlot k->operandAt c n=atReg c k.
Proof. intros F;unfold operandAt;cbv zeta;rewrite F;reflexivity. Qed.

Lemma vector_values g rs args_:forall base result a n,
 arguments g rs args_ base=Some result->getArg args_ n=Some a->
 exists v,operand g rs a=Some v.
Proof.
 induction args_ as [|b rest IH];intros base result a n V E;[discriminate|].
 cbn [arguments] in V.
 destruct (operand g rs b) eqn:S;[|discriminate].
 destruct (arguments _ _ _ _) eqn:H;[|discriminate].
 destruct n.
 - injection E as <-;eauto.
 - exact (IH _ _ _ _ H E).
Qed.
Lemma call_slots {D} (c u:Cursor D) dest:
 stack (now c)=[]->pc (now c)=inputPC callPlan->
 I.eqb (inputPC callPlan) dest=false->
 segment image dest c=Some u->
 (exists v,operandAt c receiverArg=Some v) /\ exists v,operandAt c originalArg=Some v.
Proof.
 intros S L K A. unfold segment in A.
 destruct (rest c) as [|ev t];cbn [until] in A;rewrite S,L,K in A;[discriminate|].
 assert (site:exists op,fetch image (inputPC callPlan)=Some op /\ opcode op=Op_call).
 { let z:=eval vm_compute in (fetch image (inputPC callPlan)) in
   lazymatch z with Some ?i=>exists i;split;reflexivity end. }
 destruct site as [op [F O]]. unfold enact at 1 in A. rewrite L,F in A.
 unfold perform,dispatch in A;cbv zeta in A;rewrite O in A.
 unfold call in A. destruct (arguments _ _ _ _) eqn:T;[|discriminate].
 unfold operandAt,actualArgument,argumentsAt,dataIndex;cbv zeta.
 rewrite L,F,O.
 assert (R:forall n k,actualArgument (inputPC callPlan) n=atSlot k->
   exists v,operand (symbols (now c)) (regs (active (now c))) (arg 0%uint63 64%uint63 k 0%uint63)=Some v).
 { unfold actualArgument,argumentsAt,dataIndex,atSlot. rewrite F,O.
   intros n k A_. exact (vector_values _ _ _ _ _ _ _ T A_). }
 destruct origins as [I [_ [J _]]].
 unfold actualArgument,argumentsAt,dataIndex in I,J. rewrite F,O in I,J.
 rewrite I,J. split;[apply (R receiverArg)|apply (R originalArg)];reflexivity.
Qed.
Definition traced {D} (r:Run D) (atComparison:Cursor D):=
 exists before accessor atWriter result,
 advance image (sampled callPlan) (start r)=Some before /\
 advance image toAccess before=Some accessor /\
 segment image publicationPC accessor=Some atWriter /\
 advance image fromPublication atWriter=Some atComparison /\
 pc (now before)=inputPC callPlan /\ pc (now accessor)=accessPC /\
 pc (now atWriter)=publicationPC /\
 pc (now atComparison)=comparisonPC (prefix callPlan) /\
 (match fetch image storagePC with Some i=>Some (opcode i,dst i)|_=>None end)=Some (Op_alloca,storageSlot) /\
 operandAt before originalArg=atReg before (inputReg callPlan) /\
 operandAt before originalArg=operandAt atWriter (documentArgument (writer abi)) /\
 operandAt before receiverArg=operandAt accessor 0 /\
 (exists v,operandAt before receiverArg=Some v) /\ (exists v,operandAt before originalArg=Some v) /\
 answered accessor result /\
 operandAt atComparison 1=Some result.
Theorem exact_origin {D} (r:Run D) (u:Cursor D):
 advance image (prefix callPlan) (start r)=Some u->traced r u.
Proof.
 destruct prefixShape as [Parts [Start [Store [Read [N [R [B [Safe End]]]]]]]].
 intros K. rewrite Parts,after_append in K.
 destruct (advance _ (sampled _) _) as [before|] eqn:W;[|discriminate].
 rewrite after_append in K. destruct (advance _ toAccess _) as [getter|] eqn:A;[|discriminate].
 cbn [advance] in K. destruct (segment _ publicationPC _) as [writer_|] eqn:E;[|discriminate].
 destruct (stage_path _ _ _ _ _ _ (start r) before Start eq_refl eq_refl W) as [S [L _]].
 destruct (stage_path _ _ _ _ _ _ _ _ Store S L A) as [T [P Stable]].
 destruct (library_read _ _ _ _ _ _ _ _ _ _ Read N R B Safe T P E)
    as [U [J [Live [result [Return Keep]]]]].
 destruct (stage_path _ _ _ _ _ _ _ _ End U J K) as [Z [Q Protected]].
 destruct origins as [I [II [III [IV [V Local]]]]].
 exists before,getter,writer_,result.
 split;[exact W|]. split;[exact A|]. split;[exact E|]. split;[exact K|].
 split;[exact L|]. split;[exact P|]. split;[exact J|]. split;[exact Q|]. split;[exact Local|].
 assert (Values:(exists v,operandAt before receiverArg=Some v) /\
                 exists v,operandAt before originalArg=Some v).
 { cbn [advance toAccess] in A. destruct (segment _ _ before) as [a|] eqn:H;[|discriminate].
   exact (call_slots before a accessPC S L eq_refl H). }
 destruct Values as [Cell Live_].
 split;[apply recovered_operand;now rewrite L|].
 assert (StableCell:operandAt before receiverArg=operandAt getter 0).
 { rewrite (recovered_operand before receiverArg storageSlot ltac:(now rewrite L)),
         (recovered_operand getter 0 storageSlot ltac:(now rewrite P)).
   symmetry;exact (Stable storageSlot (or_intror (or_introl eq_refl))). }
 split.
 { rewrite (recovered_operand before originalArg (inputReg callPlan) ltac:(now rewrite L)),
         (recovered_operand writer_ (documentArgument (writer abi)) (inputReg callPlan) ltac:(now rewrite J)).
   unfold atReg. now rewrite Live, (Stable _ (or_introl eq_refl)). }
 split;[exact StableCell|]. split;[exact Cell|]. split;[exact Live_|].
 split;[exact Return|]. rewrite (recovered_operand u 1 compareLeft ltac:(now rewrite Q)).
 unfold atReg. now rewrite (Protected _ (or_introl eq_refl)).
Qed.

Definition actualPointers {D} (r:Run D) (c:Cursor D) n src left:=
 exists first getter writer_ srcValue copyValue,
 advance image (sampled callPlan) (start r)=Some first /\
 n=Datatypes.length (past first) /\
 advance image toAccess first=Some getter /\
 segment image publicationPC getter=Some writer_ /\
 advance image fromPublication writer_=Some c /\
 operandAt first originalArg=Some srcValue /\
 operandAt writer_ (documentArgument (writer abi))=Some srcValue /\
 defined srcValue=true /\ src=wrap 64%uint63 (raw srcValue) /\
 answered getter copyValue /\ operandAt c 1=Some copyValue /\
 defined copyValue=true /\ left=wrap 64%uint63 (raw copyValue).
Theorem pointers {D} (r:Run D) c n src left right i:
 advance image (prefix callPlan) (start r)=Some c->
 measured (inputReg callPlan) (advance image (sampled callPlan) (start r))=Some (n,src)->
 comparator image callPlan=Some i->operandData (now c) i=Some (left,right)->
 actualPointers r c n src left.
Proof.
 intros V Input F Q. destruct (exact_origin _ _ V) as
  [a [b [w [v [A [B [C [T [_ [_ [_ [End [_ [R [L [_ [_ [_ [H J]]]]]]]]]]]]]]]]]]].
 rewrite A in Input. unfold measured in Input.
 destruct (lookup _ _) as [u|] eqn:U;[|discriminate].
 destruct (defined u) eqn:Def;[|discriminate]. injection Input as <- <-.
 assert (X:exists x y,args i=x::arg 0%uint63 64%uint63 compareLeft 0%uint63::y::[]).
 { let t:=eval vm_compute in (comparator image callPlan) in
   change (t=Some i) in F. injection F as <-. do 2 eexists;reflexivity. }
 destruct X as [x [y X]]. unfold operandData in Q;rewrite X in Q;cbv zeta in Q.
 unfold scalar at 1 in Q. cbn [operand kind I.eqb lo] in Q.
 pose proof J as Argument. rewrite (recovered_operand c 1 compareLeft ltac:(rewrite End;reflexivity)) in J.
 unfold atReg in J. rewrite J in Q. destruct (defined v) eqn:S;[|discriminate].
 destruct (scalar _ _ _) in Q;[|discriminate]. injection Q as <- _.
 exists a,b,w,u,v. unfold atReg in R. rewrite U in R. repeat split;try assumption;try congruence.
Qed.
End Origin.
