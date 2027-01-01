(* From the projected row and cached search loop to the exact physical
   spelling, including the untouched fields to the left and right. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Bridge Selection Restriction Damage Reload ScopeBoundaries InlineProgram InlineScope
 MathProgram MathScope MathKernel SourceLex SourceMarkup FormulaWriterProgram
 FormulaReceiptsProgram FormulaReceipts DelimiterCompetition CellShieldProgram
 CellShield SearchState.
Require SeamReparse CallbackProgram ParserBytes HtmlProgram LocationLoop DelimiterCuts
 MergedRanges Outside.

Lemma lengths read all tail:
 length (projected read all tail)=length (row all tail).
Proof.
 unfold projected. rewrite <-native_projection. unfold shielded. rewrite map_length.
 set (s:=syntaxRow all tail).
 pose proof (original_exact (captureInput (CallbackProgram.collect read) s) 0 s) as E.
 apply (f_equal (@length nat)) in E. unfold originalUnits in E. rewrite map_length in E.
 rewrite E. apply whole_size.
Qed.
Definition segment read xs f rest tail:=
 let start:=length (earlier xs f) in
 let wire:=projected read (xs++f::rest) tail in
 lane (cellOpaque (body f)) (body f) (selected wire start (length (body f))).
Lemma segment_length read xs f rest tail:
 length (syntaxData (segment read xs f rest tail))=length (body f).
Proof.
 cbn [segment syntaxData]. unfold selected. apply keep_length.
 assert (L:length (projected read (xs++f::rest) tail)=
           length (earlier xs f)+(length (body f)+length (row rest tail))).
 { rewrite lengths,(proj1 (row_at xs f rest tail)),!length_app. reflexivity. }
 rewrite consumed by (rewrite L;apply le_plus). rewrite L,sub_plus. apply le_plus.
Qed.
Lemma past_prefix s n k:forall a,
 skipn k (selected s a (k+n))=selected s (a+k) n.
Proof.
 intro a. unfold selected. rewrite (MergedRanges.skip_sum a k).
 generalize (skipn a s). induction k;intros [|x t];try reflexivity.
 - now destruct k,n.
 - apply IHk.
Qed.

Theorem search_to_cut read xs f rest tail state p r :
 let position:=length (earlier xs f) in let band:=segment read xs f rest tail in
 let stream:=actual [band] state position in
 let all:=xs++f::rest in
 ParserBytes.bounded (row all tail) -> Cold position state ->
 DelimiterCuts.In (p,r) stream ->
 exists pre c t d data suffix,
 p=position+length pre /\ body f=pre++c::t /\
 p+width r<=position+length (body f) /\
 gated read (syntaxRow all tail) p c /\
 payload r=decodePayload (trim data) /\
 DelimiterCuts.complete (LocationLoop.object p (p+width r)) (row all tail)
   (earlier xs f++pre) (candidate d (displayed r) data) (suffix++row rest tail).
Proof.
 intros pos band stream all W C H. unfold stream in H. rewrite many in H by exact C.
 cbn [uncached] in H. rewrite append_nil in H. unfold events in H.
 destruct (SearchState.opaque band) eqn:O;[contradiction|].
 apply actual_site in H. destruct H as [j [J [P E]]].
 assert (M:length (syntaxData band)=length (body f)) by apply segment_length.
 rewrite M in J. change (cellOpaque (body f)=false) in O.
 assert (L:Nat.leb j (length (body f))=true) by (apply le_bool;exact (trans (le_S _ _ (le_n _)) J)).
 pose proof (take_drop (body f) j) as B. set (pre:=firstn j (body f)) in *.
 assert (A:length pre=j) by (apply keep_length,L).
 assert (K:length (skipn j (body f))=length (body f)-j) by (apply consumed,L).
 destruct (skipn j (body f)) as [|c t] eqn:R.
 - apply (f_equal (@length nat)) in B. rewrite length_app,A,<-plus_n_O in B.
   exfalso. rewrite B in J. exact (no_cycle J).
 - assert (Z:scan read all tail (length (earlier xs f)+length pre)=Some r).
   { unfold scan,atPosition,all. rewrite reach_field by now rewrite A. cbn [MathProgram.opaque stop].
     rewrite O,A. assert (D:length (earlier xs f)+length (body f)-(length (earlier xs f)+j)=length (c::t)).
     { rewrite K. generalize (length (earlier xs f)). intro k.
       clear. induction k;[reflexivity|exact IHk]. }
     rewrite D. change (issue (skipn j (body f))
       (skipn j (selected (projected read (xs++f::rest) tail) pos (length (body f))))=Some r) in E.
     rewrite R in E. assert (F:length (body f)=j+length (c::t)) by
        (rewrite K;exact (eq_sym (split_order _ _ L))).
     rewrite F,past_prefix in E. pose proof (proj1 (same_focus xs f rest tail pre (c::t) O (eq_sym B))) as G.
     rewrite A in G. now rewrite G. }
   destruct (cell_delivery read xs f rest tail pre c t r W (eq_sym B)
     ltac:(now rewrite length_app)) as [_ [V [G [d [data [suffix [Spell [Payload Cut]]]]]]]].
   exists pre,c,t,d,data,suffix. rewrite length_app,A in G,Cut.
   subst p. split;[now rewrite A|]. split;[symmetry;exact B|]. split;[|auto].
   rewrite <-B,length_app,A,<-assoc. apply plus_both;[constructor|apply plus_both;[constructor|exact V]].
Qed.
Print Assumptions search_to_cut.
