(* Flush pending commas/defaults up to the next retained field. Every
   surviving field is an original slice. No JSON reserialization occurs
   between the scanner and the two private representations. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Native NativeEdit Rendering StringEditor
 Rank Balance Selection Restriction Damage Reload IndexedRows ScopeBoundaries
 Fields Lineage LegacyProgram FooterTransfer FieldPositions FooterRanges.
Require SparseReplay.

Lemma unchanged pre p :
 before (prefixPlan pre p)=pre++before p /\ after (prefixPlan pre p)=pre++after p.
Proof. destruct p;cbn [prefixPlan before after];split;try reflexivity;now rewrite <-app_assoc. Qed.
Theorem replacement pre old fresh p :
 before (flushGap pre old fresh p)=pre++old++before p /\
 after (flushGap pre old fresh p)=pre++fresh++after p.
Proof.
 unfold flushGap. destruct (sameText _ _) as [->|_].
 - rewrite !app_assoc. apply unchanged.
 - now split.
Qed.

Lemma exact_field values i : i<length values ->
 let a:=offset values i in let v:=lookup values i in
 skipn a (91::encode values)=v++skipn (a+length v) (91::encode values).
Proof.
 intros L a v. destruct (field_split _ _ L) as [pre [post [E [P _]]]].
 unfold a,v. rewrite E,P.
 change (skipn (length (91::pre)) ((91::pre)++lookup values i++post)=
    lookup values i++skipn (length (91::pre)+length (lookup values i))
      ((91::pre)++lookup values i++post)).
 rewrite drop_prefix,app_assoc,<-length_app,drop_prefix. reflexivity.
Qed.
Definition realizes data cursor lead tail output p:=
 before p=lead++skipn cursor (91::data)++tail /\ after p=lead++output++tail.

Theorem plan_exact values copied links :
 Admitted values copied links ->
 forall first acc lead tail,
 exists p,fieldPlan values links first copied acc lead tail=Some p /\
   realizes (encode values) copied lead tail (acc++render first links values) p.
Proof.
 intro G. induction G as [c B|c t A IH|c i t I L A IH];intros f a pre post.
 - cbn [fieldPlan length]. rewrite (proj1 (le_bool _ _) B).
   eexists. split;[reflexivity|]. cbn [render]. rewrite append_nil. apply replacement.
 - cbn [fieldPlan render].
   destruct (IH false ((a++separator f)++absent) pre post) as [p [H K]].
   exists p. split;[exact H|]. rewrite <-!app_assoc in K. exact K.
 - cbn [fieldPlan]. unfold Nat.ltb. rewrite (proj1 (le_bool _ _) I),(proj1 (le_bool _ _) L).
   destruct (IH false [] (lookup values i) post) as [p [H [B D]]].
   rewrite H. cbn [andb option_map]. eexists. split;[reflexivity|].
   unfold realizes. destruct (replacement pre
      (selected (91::encode values) c (offset values i-c)) (a++separator f) p) as [X Y].
   split.
   + pose proof (concat_skipn (91::encode values) c (offset values i-c)) as E.
     rewrite (SparseReplay.count_gap L),(exact_field _ _ I) in E.
     now rewrite X,B,E,<-!app_assoc.
   + rewrite Y,D. cbn [render copy app]. now rewrite <-!app_assoc.
Qed.

Theorem actual_plan old values plan cap fresh leading trailing :
 Ordered old -> Ordered fresh ->length values=length old ->
 let ranks:=map (link (point old) values plan cap) fresh in
 exists p,fieldPlan values ranks true 1 [] leading trailing=Some p /\
   before p=leading++encode values++trailing /\
   after p=leading++encode (map (fun j=>inheritAt (point old) values plan j cap) fresh)++trailing.
Proof.
 intros O W C ranks. assert (L:ascending (point old) (length values)) by (rewrite C;now apply native_ranks).
 pose proof (ready _ _ plan cap L fresh 1 W (le_n_S _ _ (le_0_n _)) (fun _ i _ _=>base_offset values i)) as Steps.
 destruct (plan_exact _ _ _ Steps true [] leading trailing) as [p [F [B A]]].
 exists p. split;[exact F|]. split;[exact B|]. now rewrite emitted,association in A.
Qed.
Print Assumptions actual_plan.
