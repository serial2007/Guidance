(* Connect an arbitrary reached instruction in a replay to the ordered
   native argument vector. A nested invocation at a repeated site is not
   singled out using a caller-supplied rank. *)
Require Import Activation Opening Generated NativeCodec Freeze Capture.
Module ABITrace.
Definition RecordAt {D} p (xs:list (Step D)) b (c:Cursor D):=
 exists pre more,xs=pre++more /\ Datatypes.length pre=Datatypes.length (past c) /\
 rest c=map emit more /\ synchronized p (now c) more b.
Lemma initialMark {D} p (a:InvocationPair D) b:
 synchronized p (initial (entryData (receiptOf a))) (chronology a) b->
 RecordAt p (chronology a) b (start (receiptOf a)).
Proof. intro H. exists [],(chronology a);auto. Qed.
Lemma reaches {D} p dest (xs:list (Step D)) b c u:
 RecordAt p xs b c->segment p dest c=Some u->RecordAt p xs b u.
Proof.
 intros [pre [more [E [Pos [R H]]]]] L.
 unfold segment in L. rewrite R in L.
 revert pre E Pos L. generalize (past c). clear R. induction H;intros log pre B Pos K;
 cbn [map until] in K;destruct (match stack s with []=>I.eqb (pc s) dest|_=>false end).
 - injection K as <-. exists pre,(x::[]). split;[exact B|]. split;[exact Pos|]. split;[reflexivity|]. now apply syncDone.
 - rewrite H1 in K. discriminate.
 - injection K as <-. exists pre,(x::xs0). split;[exact B|]. split;[exact Pos|]. split;[reflexivity|].
   eapply syncNext;eassumption.
 - rewrite H1 in K. apply (IHsynchronized (s::log) (pre++x::[]));[| |exact K].
   + rewrite B. clear. induction pre;cbn;congruence.
   + cbn [Datatypes.length]. rewrite <-Pos. clear. induction pre;cbn;congruence.
Qed.
Lemma through_anchors {D} p stops (xs:list (Step D)) b c u:
 RecordAt p xs b c->advance p stops c=Some u->RecordAt p xs b u.
Proof.
 revert c. induction stops as [|h t IH];intros c C L;[now injection L as <-|].
 cbn [advance] in L. destruct (segment _ _ _) eqn:E;[|discriminate].
 exact (IH _ (reaches _ _ _ _ _ _ C E) L).
Qed.
Definition mark {D} (x:Step D):=(location x,bindings x).
Definition outerMark {D} (x:InstructionEvent D):=(ordinal x,abiWords x).
Lemma follows_call {D} p (xs:list (Step D)) b c i:
 RecordAt p xs b c->fetch p (pc (now c))=Some i->directCall i=true->
 exists left start first right s,
 map mark xs=left++(small (pc (now c)),start)::(small (x i),first)::right /\
 Datatypes.length left=Datatypes.length (past c) /\
 Semantics.call (now c) i=Next s /\ observedArguments p s=Some first.
Proof.
 intros [pre [more [-> [Pos [_ H]]]]] F A. rewrite map_append.
 assert (J:forall ev:Event D,enact p (now c) ev=Semantics.call (now c) i).
 { intros. unfold enact. rewrite F. unfold directCall in A. unfold perform,dispatch.
   destruct (opcode i);try discriminate;reflexivity. }
 inversion H as [q event_ r G T C|q z t tail r G T C S];subst.
 - rewrite J in C. unfold Semantics.call in C. destruct (arguments _ _ _ _) in C;discriminate.
 - rewrite J in C. pose proof C as B. unfold Semantics.call in B.
   destruct (arguments _ _ _ _) eqn:L;[|discriminate].
   assert (I:pc t=x i) by (injection B as <-;reflexivity).
   destruct G as [W _]. inversion S;subst.
   all:destruct H0 as [E [_ K]];exists (map mark pre),(bindings z),(bindings x);
      eexists;exists t;split;[cbn [map];unfold mark;rewrite W,E,I;reflexivity|].
   all:split;[rewrite <-Pos;clear;induction pre;cbn;congruence|split;assumption].
Qed.
Definition writerWord s words:=
 exists value,lookup (regs (active s)) (inputReg callPlan)=Some value /\
     defined value=true /\
     argument words (documentArgument (writer abi))=Some (wrap 64%uint63 (raw value)).
Definition binding p i s:=
 directCall i=true /\ small (x i)=bodyStart (writer abi) /\
 forall t words,Semantics.call s i=Next t->
 observedArguments p t=Some words->writerWord s words.
Lemma vector s:exists i,fetch image publicationPC=Some i /\ binding image i s.
Proof.
 let code:=eval vm_compute in (fetch image publicationPC) in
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
 injection W as <-. unfold writerWord. cbn [abi writer documentArgument inputReg callPlan argument].
 match goal with |-exists w, _ /\ _ /\ Some (wrap _ (raw ?v))=_=>exists v end.
 repeat match goal with H:operand _ _ _=Some _ |- _=>cbn [operand I.eqb kind lo] in H end.
 repeat split;assumption.
Qed.
Definition occursAt (xs:list (nat*list Z)) where_ next ptr :=
 exists pre actual words post,
 xs=pre++(where_,actual)::(next,words)::post /\
 argument words (documentArgument (writer abi))=Some ptr.
Lemma measured_input {D} (xs:list (Step D)) b (a:Run D) c:
 RecordAt image xs b (start a)->
 advance image (prefix callPlan) (start a)=Some c->
 exists n src,
   Correspondence.measured (inputReg callPlan) (advance image (sampled callPlan) (start a))=
     Some (n,src) /\
   occursAt (map mark xs) (encodeSite measuredSites) (bodyStart (writer abi)) src.
Proof.
 intros I T.
 destruct (Origin.exact_origin _ _ T) as
  [f [g [w [v [F [G [U [_ [_ [_ [Where [_ [_ [L [R _]]]]]]]]]]]]]]].
 assert (At:RecordAt image xs b w).
 { eapply reaches;[|exact U]. eapply through_anchors;[|exact G].
   eapply through_anchors;[exact I|exact F]. }
 destruct (vector (now w)) as [op [Fetch [Direct [Entry Match]]]].
 rewrite <-Where in Fetch.
 destruct (follows_call _ _ _ _ _ At Fetch Direct) as
    [pre [start_ [words [post [s [Tape [_ [Call Args]]]]]]]].
 destruct (Match _ _ Call Args) as [z [Z [Def Src]]].
 rewrite (Origin.recovered_operand w _ (inputReg callPlan)
      ltac:(rewrite Where;exact (proj1 (proj2 Origin.origins)))) in R.
 unfold Origin.atReg in L,R. rewrite L in R.
 exists (Datatypes.length (past f)),(wrap 64%uint63 (raw z)).
 split.
 - rewrite F. unfold Correspondence.measured. rewrite R,Z,Def. reflexivity.
 - exists pre,start_,words,post. split;[now rewrite Tape,Entry,Where|exact Src].
Qed.
Lemma absent_mark {D} site (xs:list (InstructionEvent D)) pre args rest:
 unvisited site xs=true->
 map outerMark xs=pre++(site,args)::rest->False.
Proof.
 revert xs. induction pre as [|a t IH];intros [|q l] W E;try discriminate;
 cbn [map app outerMark] in E;cbn [unvisited] in W;
 destruct (nat_dec (ordinal q) site) as [K|K];try discriminate.
 - now injection E.
 - injection E as _ H. exact (IH l W H).
Qed.
Lemma after_unique {D} site (xs:list (InstructionEvent D)) pre args rest:
 uniqueSite site xs=true->
 map outerMark xs=pre++(site,args)::rest->
 map outerMark (remaining (Boundary.through (fun pc=>same nat_dec pc site) xs))=rest.
Proof.
 revert xs. induction pre as [|a t IH];intros [|q l] W E;try discriminate;
   cbn [map app outerMark] in E;unfold uniqueSite in W;cbn [Boundary.through] in *.
 - injection E as Q _ T. unfold same. rewrite Q. destruct (nat_dec _ _);[exact T|contradiction].
 - injection E as _ T. destruct (same nat_dec (ordinal q) site) eqn:K.
   + exfalso. exact (absent_mark _ _ _ _ _ W T).
   + exact (IH _ W T).
Qed.
Theorem encoder_word {D} (h:Stream D) ptr:
 occursAt (map outerMark (records h)) (encodeSite measuredSites) (bodyStart (writer abi)) ptr->
 let e:=recover abi (encodeSite measuredSites) (decodeSite measuredSites) h in
 initialObject abi e<>None->
 argument (operandsAtCall (encoder e)) (documentArgument (writer abi))=Some ptr.
Proof.
 intros [pre [z [words [post [F S]]]]] e I.
 unfold e,recover,initialObject in *. cbn [encoder] in *.
 unfold gatherAt in *.
 destruct (uniqueSite _ _) eqn:U.
 2:{ exfalso. apply I,absent. }
 pose proof (after_unique _ _ _ _ _ U F) as R.
 unfold segmentAt in I|-*. cbv zeta in I|-*.
 destruct (remaining _) as [|q tail] eqn:Y.
 { exfalso. apply I,absent. }
 destruct (onEntry _ _).
 2:{ exfalso. apply I,absent. }
 cbn [map outerMark] in R. injection R as _ A _.
 cbn [activeCall operandsAtCall]. now rewrite A.
Qed.
End ABITrace.
