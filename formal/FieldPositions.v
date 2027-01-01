(* An external JSON reader is used only for acceptance and arity.
   Accepted raw spans must also be in order, return to depth zero and
   contain exactly the lexical items consumed by the transfer program. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Operations Rendering NativeEdit StringEditor Rank Balance
 Selection Restriction Damage Reload Metadata Fields FieldIntervals.

Fixpoint indexed base (values:list Text) :=
 match values with
 | []=>[]
 | h::tail=>(base,base+length h)::indexed (S (base+length h)) tail end.
Lemma entries base values :length (indexed base values)=length values.
Proof. revert base. induction values;intro x;[reflexivity|]. cbn [indexed length]. now rewrite IHvalues. Qed.
Lemma comma_state s c : comma s c=true -> s=top /\ c=44 /\ next s c=top.
Proof.
 destruct s as [[| |] [|n]];try discriminate.
 cbn [comma]. intro H. apply eqb_true in H. subst c. repeat split.
Qed.

Fixpoint safe s data:Prop:=
 match data with
 | []=>s=top
 | c::tail=>underflow s c=false /\ safe (next s c) tail end.
Lemma scanned data:forall s start i,
 (exists ranges,slices s start i data=Some ranges) <-> safe s data.
Proof.
 induction data as [|c t IH];intros s start i.
 - destruct s as [[| |] [|d]];cbn [slices ended safe top];split;
     try solve [intros [v E];discriminate|discriminate|now eexists|reflexivity].
 - cbn [slices safe]. destruct (underflow s c);[split;[intros [? E];discriminate|intros [E _];discriminate]|].
   destruct (comma s c).
   + rewrite <-(IH _ (S i) (S i)). destruct (slices _ _ _ _) as [y|];cbn [option_map].
     * split;[intro;split;[reflexivity|now eexists]|intro;now eexists].
     * split;[intros [v E];discriminate|intros [_ [v E]];discriminate].
   + rewrite (IH _ start (S i)). tauto.
Qed.
Lemma lexical data:forall s,safe s data ->
 let r:=scanFields s data in field s (headRow r) /\ wellDelimited (tailRows r).
Proof.
 induction data as [|c t IH];intros s V;[split;[exact V|exact I]|].
 destruct V as [_ V]. specialize (IH _ V). cbn [scanFields].
 destruct (comma s c) eqn:E.
 - destruct (comma_state _ _ E) as [A [_ K]]. rewrite K in IH|-*.
   split;[exact A|exact IH].
 - split;[exact (conj E (proj1 IH))|exact (proj2 IH)].
Qed.

Lemma bounds data:forall s start pre ranges,
 slices s start (start+length pre) data=Some ranges ->
 let r:=scanFields s data in
 ranges=indexed start ((pre++headRow r)::tailRows r).
Proof.
 induction data as [|c t IH];intros s start pre ranges.
 - cbn [slices]. destruct (ended s);[|discriminate].
   intro E. injection E as <-. cbn [scanFields headRow tailRows indexed].
   assert (N:pre++[] = pre) by (clear;induction pre;cbn;congruence).
   now rewrite N.
 - cbn [slices scanFields]. destruct (underflow s c);[discriminate|].
   destruct (comma s c) eqn:C.
   + destruct (slices _ _ _ _) as [r|] eqn:H;[|discriminate].
     intro E. injection E as <-.
     pose proof (IH (next s c) (S (start+length pre)) [] r) as K.
     cbn [length] in K. rewrite <-plus_n_O in K. specialize (K H).
     cbn [indexed headRow tailRows app] in K|-*.
     assert (N:pre++[] = pre) by (clear;induction pre;cbn;congruence).
     now rewrite N,K.
   + intro H. pose proof (IH (next s c) start (pre++[c]) ranges) as K.
     rewrite length_app,assoc in K. cbn [length] in K. rewrite <-plus_n_Sm,<-plus_n_O in K.
     specialize (K H). now rewrite <-app_assoc in K.
Qed.

Definition rawFields data:=let r:=scanFields top data in headRow r::tailRows r.
Theorem accepted expected isArray count data rs :
 fields expected isArray count data=Some rs ->
 expected<>0 /\ isArray=true /\ count=expected /\ safe top data /\
 wellDelimited (rawFields data) /\ encode (rawFields data)=data /\
 rs=indexed 1 (rawFields data) /\ length (rawFields data)=expected.
Proof.
 unfold fields. destruct (andb _ _) eqn:E;[|discriminate].
 apply andb_iff in E as [[P I]%andb_iff C]. apply eqb_true in C.
 assert (N:expected<>0) by (intro H;subst;discriminate).
 destruct (slices _ _ _ _) as [r|] eqn:U;[|discriminate].
 destruct (Nat.eqb (length r) expected) eqn:L;[|discriminate]. intro H. injection H as <-.
 pose proof (proj1 (scanned data top 1 1) (ex_intro _ r U)) as S.
 pose proof (bounds data top 1 [] r U) as K. change (r=indexed 1 (rawFields data)) in K.
 apply eqb_true in L. rewrite K,entries in L.
 split;[exact N|]. split;[exact I|]. split;[exact C|]. split;[exact S|].
 split;[exact (lexical data top S)|]. split;[|auto].
 pose proof (exact_lexemes data top) as X. unfold rawFields.
 destruct (scanFields _ _). exact X.
Qed.
Print Assumptions accepted.
