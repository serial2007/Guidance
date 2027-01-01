(* Every pending edit starts immediately after the opening bracket or
   before an actual delimiter. Its right endpoint is immediately after
   a real separator or before the closing bracket. Arbitrary UTF-16 in
   the item and the neighbouring document cannot invalidate such cuts. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Native NativeEdit Rendering StringEditor
 Rank Balance Selection Restriction Damage Reload IndexedRows ScopeBoundaries
 Fields Lineage LegacyProgram FooterTransfer FieldPositions FooterRanges.
Require RuleSeam SparseReplay PageSplice.

Lemma preceding l c rest : RuleSeam.plain c ->
 seam ((l++[c])++rest) (length (l++[c]))=true.
Proof. intro P. rewrite length_app,<-app_assoc. exact (@RuleSeam.last_safe l c rest P). Qed.
Lemma following l c rest : RuleSeam.plain c -> c<>LF ->
 seam (l++c::rest) (length l)=true.
Proof. intros P Q. apply RuleSeam.first_safe;[exact P|right;now left]. Qed.
Lemma guarded l h rest : RuleSeam.plain h ->
 seam ((l++[h])++rest) (length l+1)=true.
Proof. intro H. rewrite <-app_assoc. exact (@RuleSeam.last_safe l h rest H). Qed.

Definition cuts s base items :=
 seam s (base+length (encode items))=true /\
 forall i,i<length items ->
 let start:=base+(offset items i-1) in
 seam s start=true /\ seam s (start+length (lookup items i))=true.

Lemma envelope l xs r:
 let prefix:=l++[91] in
 let s:=prefix++encode xs++93::r in
 seam s (length prefix)=true /\ cuts s (length prefix) xs.
Proof.
 intros prefix s. split.
 - apply preceding. split;[apply le_bool;reflexivity|discriminate].
 - split.
   + unfold s. rewrite app_assoc,<-length_app. apply following;
       [split;[apply le_bool;reflexivity|discriminate]|discriminate].
   + intros i L start. destruct (field_split xs i L) as [a [b [U [I [A B]]]]].
     assert (X:start=length (prefix++a)).
     { unfold start. rewrite I,length_app. replace (S (length a)-1) with (length a)
         by now destruct (length a). reflexivity. }
     unfold s. rewrite U,X,<-!app_assoc,(app_assoc prefix a).
     split.
     * destruct A as [->|[t ->]].
       -- rewrite append_nil. unfold prefix. apply preceding.
          split;[apply le_bool;reflexivity|discriminate].
       -- rewrite (app_assoc prefix t [44]). apply preceding.
          split;[apply le_bool;reflexivity|discriminate].
     * rewrite app_assoc,<-length_app. destruct B as [->|[t ->]];apply following;
          try split;try discriminate;apply le_bool;reflexivity.
Qed.

Lemma carry_safe s prefix p i:
 NativeEdit.legal s (i+length prefix) p ->NativeEdit.legal s i (prefixPlan prefix p).
Proof.
 destruct p;[auto|]. cbn [prefixPlan NativeEdit.legal]. now rewrite length_app,assoc.
Qed.
Lemma flushed s i keep old v q:
 seam s (i+length keep)=true ->
 seam s (i+length keep+length old)=true ->
 NativeEdit.legal s (i+length keep+length old) q ->
 NativeEdit.legal s i (flushGap keep old v q).
Proof.
 intros X Y L. unfold flushGap. destruct (sameText _ _);[|now repeat split].
 apply carry_safe. now rewrite length_app,assoc.
Qed.
Lemma span_end base c a:
 1<=c ->c<=a ->base+(c-1)+(a-c)=base+(a-1).
Proof.
 intros L R.
 assert (C:1+(c-1)=c) by apply SparseReplay.count_gap,L.
 assert (D:1+(a-1)=a) by apply SparseReplay.count_gap,(trans L R).
 rewrite <-assoc. f_equal. rewrite <-(sub_plus 1 (c-1+(a-c))),assoc,C.
 now rewrite (SparseReplay.count_gap R).
Qed.
Lemma skip_length values i c:
 i<length values -> c<=offset values i ->
 length (selected (91::encode values) c (offset values i-c))=offset values i-c.
Proof.
 intros K V. apply SourceCall.selected_size. rewrite (SparseReplay.count_gap V).
 apply le_bool. exact (trans (plus_left _ _) (cap_value _ _ K)).
Qed.

Theorem loop_safe s base values c ranks :
 cuts s base values -> Admitted values c ranks ->
 forall start leading first acc trailing plan,
 1<=c -> start+length leading=base+(c-1) ->
 seam s (start+length leading)=true ->
 fieldPlan values ranks first c acc leading trailing=Some plan ->
 NativeEdit.legal s start plan.
Proof.
 intros [End Edges] G.
 induction G as [c C|c t T IH|c k t I L T IH];intros start lead first acc tail q D B X H.
 - cbn [fieldPlan length] in H. rewrite (proj1 (le_bool _ _) C) in H.
   injection H as <-. apply flushed;[exact X| |exact I].
   rewrite consumed by (apply le_bool;exact C).
   rewrite B,(span_end _ _ _ D C).
   replace (S (length (encode values))-1) with (length (encode values))
     by (cbn;now destruct (length (encode values))). exact End.
 - cbn [fieldPlan] in H. eapply IH;eassumption.
 - cbn [fieldPlan] in H. unfold Nat.ltb in H.
   rewrite (proj1 (le_bool _ _) I),(proj1 (le_bool _ _) L) in H.
   destruct (fieldPlan _ _ _ _ _ _ _) as [p|] eqn:R;[|discriminate]. injection H as <-.
   destruct (Edges _ I) as [A Z].
   apply flushed;[exact X| |];rewrite (skip_length _ _ _ I L),B,(span_end _ _ _ D L).
   + exact A.
   + eapply IH;[exact (trans (base_offset values k) (plus_left _ _))| |exact Z|exact R].
     rewrite <-assoc. f_equal. destruct (offset values k) as [|a] eqn:E.
     * pose proof (base_offset values k) as J. rewrite E in J. inversion J.
     * assert (Zero:forall i,i-0=i) by (intros [|n];reflexivity). cbn [Nat.sub Nat.add]. now rewrite !Zero.
Qed.
Theorem field_seams old values plan cap fresh l r p :
 Ordered old ->Ordered fresh ->length values=length old ->
 fieldPlan values (map (link (point old) values plan cap) fresh) true 1 [] (l++[91]) (93::r)=Some p ->
 NativeEdit.legal ((l++[91])++encode values++93::r) 0 p.
Proof.
 intros O N K F. pose proof (envelope l values r) as [Open C].
 assert (A:ascending (point old) (length values)) by (rewrite K;now apply native_ranks).
 pose proof (ready _ values plan cap A fresh 1 N (le_n_S _ _ (le_0_n _))
             (fun _ i _ _=>base_offset values i)) as T.
 exact (loop_safe _ _ _ _ _ C T 0 _ _ _ _ p (le_n _) (plus_n_O _) Open F).
Qed.
Print Assumptions field_seams.
