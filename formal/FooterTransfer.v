(* Ownership is determined by the old anchor. A shifted ordinal is not
   an anchor. Flush copies the original field slices and inserts null
   only for an object with no predecessor. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Selection Restriction Damage Bridge Reload ScopeBoundaries IndexedRows
 Fields Lineage LegacyProgram LegacyOwnership.
Require Metadata.
Fixpoint render first links items:Text:=
 match links with
 | []=>[]
 | h::t=>separator first++copy items h++render false t items end.
Lemma append_pending links items:forall first copied acc out,
 pending items links first copied acc=Some out ->
 out=acc++render first links items.
Proof.
 induction links as [|[i|] t IH];intros f p a out E.
 - cbn [pending] in E. destruct (Nat.leb _ _);[|discriminate].
   injection E as <-. symmetry. apply append_nil.
 - cbn [pending] in E. destruct (andb _ _);[|discriminate].
   destruct (pending _ _ _ _ _) as [tail|] eqn:Q;[|discriminate].
   injection E as <-. rewrite (IH _ _ _ _ Q). cbn [render copy app]. now rewrite <-!app_assoc.
 - cbn [pending] in E. rewrite (IH _ _ _ _ E). cbn [render copy]. now rewrite <-!app_assoc.
Qed.
Lemma comma_stream links items:
 render false links items=flat_map (fun v=>44::v) (map (copy items) links).
Proof. induction links;[reflexivity|]. cbn [render map flat_map separator app]. now rewrite IHlinks. Qed.
Lemma emitted links items:render true links items=encode (map (copy items) links).
Proof. destruct links;[reflexivity|]. cbn [render map]. now rewrite comma_stream. Qed.
Lemma association pos items plan cap after:
 map (copy items) (map (link pos items plan cap) after)=map (fun j=>inheritAt pos items plan j cap) after.
Proof. induction after;[reflexivity|]. cbn [map]. rewrite IHafter. reflexivity. Qed.
Theorem exact_transfer pos items plan cap after output :
 reflow pos items plan cap after=Some output ->
 output=encode (map (fun j=>inheritAt pos items plan j cap) after).
Proof.
 intro H. pose proof (append_pending _ _ _ _ _ _ H) as K.
 now rewrite emitted,association in K.
Qed.

(* Derive totality of the flush for ordered retained intervals rather
   than assuming that the native routine returned a candidate. *)
Inductive Admitted (items:list Text):nat->list (option nat)->Prop:=
 | completed c:c<=S (length (encode items)) ->Admitted items c []
 | unowned c t:Admitted items c t ->Admitted items c (None::t)
 | surviving c i t:i<length items ->c<=offset items i ->
   Admitted items (offset items i+length (lookup items i)) t ->
   Admitted items c (Some i::t).
Theorem flush_ready items c links:
 Admitted items c links ->
 forall f a,pending items links f c a=Some (a++render f links items).
Proof.
 intro A. induction A as [c B|c t D IH|c i t L P D IH];intros f a.
 - cbn [pending render]. now rewrite (proj1 (le_bool _ _) B),append_nil.
 - cbn [pending render copy]. rewrite IH. now rewrite <-!app_assoc.
 - cbn [pending render copy]. unfold Nat.ltb.
   rewrite (proj1 (le_bool _ _) L),(proj1 (le_bool _ _) P),IH.
   cbn [andb option_map app]. now rewrite <-!app_assoc.
Qed.
Print Assumptions exact_transfer.
Print Assumptions flush_ready.

Require Adjacent PageSplice.
Lemma cap_value xs i:i<length xs ->
 offset xs i+length (lookup xs i)<=S (length (encode xs)).
Proof.
 revert i. induction xs as [|x xs IH];intros [|i] L;try solve [inversion L].
 - cbn [offset lookup encode]. unfold joinFields. cbn [headRow tailRows length].
   rewrite length_app. apply le_n_S,plus_left.
 - destruct xs as [|y t];[inversion L;inversion H0|].
   apply le_S_n in L. specialize (IH i L).
   change (length x+1+offset (y::t) i+length (lookup (y::t) i)<=S (length (x++44::encode (y::t)))).
   rewrite <-assoc,length_app. cbn [length]. rewrite <-!plus_n_Sm,<-plus_n_O.
   apply le_n_S. rewrite plus_n_Sm. exact (plus_both (le_n _) IH).
Qed.
Lemma increasing_offset xs i j:i<j ->j<length xs ->
 offset xs i+length (lookup xs i)<=offset xs j.
Proof.
 revert i j. induction xs as [|x t IH];intros i [|j] L B;try solve [inversion B|inversion L].
 destruct i as [|i].
 - cbn [offset lookup]. rewrite <-plus_n_Sm,<-plus_n_O. apply plus_left.
 - cbn [offset lookup]. rewrite <-assoc. apply plus_both;[constructor|]. apply IH;now apply le_S_n.
Qed.
Lemma result_rank pos n opt i:ownerAt pos n opt=Some i ->
 i<n /\ opt=Some (pos i).
Proof.
 unfold ownerAt. destruct opt as [q|];[|discriminate].
 destruct (Metadata.partition _ _ _ _) as [j|];[|discriminate].
 destruct (andb _ _) eqn:G;[|discriminate]. intro E. injection E as ->.
 apply andb_iff in G as [A B]. apply le_bool in A. apply eqb_true in B. now rewrite B.
Qed.
Lemma from_index q cap a b x:
 Metadata.originalFrom q 1 cap a b=Some x ->
 b<=q /\ x=a+(q-b).
Proof.
 unfold Metadata.originalFrom. destruct (Nat.ltb q b) eqn:G;[discriminate|].
 destruct (Nat.leb _ _);[|discriminate]. intro E. injection E as <-.
 split;[now apply less_true,le_bool in G|reflexivity].
Qed.
Lemma lower_bound plan:forall a b q cap x,
 lookupPlan plan a b q 1 cap=Some x -> a<=x.
Proof.
 induction plan as [t|l old val t IH];intros a b q cap x E.
 - change (Metadata.originalFrom q 1 cap a b=Some x) in E.
   destruct (from_index _ _ _ _ _ E) as [_ ->]. apply plus_left.
 - destruct (Nat.leb (b+length l) q) eqn:G.
   + rewrite cross_step in E by exact G.
     exact (trans (trans (plus_left _ _) (plus_left _ _)) (IH _ _ _ _ _ E)).
   + unfold lookupPlan in E. cbn [instructions rankAt] in E. rewrite G in E.
     unfold project in E. cbn [pastEnd beginsAt Metadata.nearChange] in E.
     destruct (Nat.ltb _ _);[discriminate|]. destruct (from_index _ _ _ _ _ E) as [_ ->]. apply plus_left.
Qed.

Lemma direct_order i j cap a b x y :
 i<j ->
 Metadata.originalFrom i 1 cap a b=Some x ->
 Metadata.originalFrom j 1 cap a b=Some y -> x<y.
Proof.
 intros L X Y. destruct (from_index _ _ _ _ _ X) as [A ->].
 destruct (from_index _ _ _ _ _ Y) as [B ->].
 apply PageSplice.plus_lt. apply (proj1 (PageSplice.plus_lt b _ _)).
 now rewrite !(split_order _ _ (proj1 (le_bool _ _) A)),(split_order _ _ (proj1 (le_bool _ _) B)).
Qed.
Theorem lookup_order plan :forall cap a b i j x y,
 i<j ->lookupPlan plan a b i 1 cap=Some x ->lookupPlan plan a b j 1 cap=Some y ->
 x<y.
Proof.
 induction plan as [t|l old val t IH];intros cap a b i j x y L X Y.
 - exact (direct_order i j cap a b _ _ L X Y).
 - destruct (Nat.leb (b+length l) i) eqn:A.
   + assert (B:Nat.leb (b+length l) j=true).
     { apply le_bool. apply le_bool in A. exact (trans A (PageSplice.weak L)). }
     rewrite cross_step in X by exact A. rewrite cross_step in Y by exact B.
     exact (IH _ _ _ _ _ _ _ L X Y).
   + unfold lookupPlan in X. cbn [instructions rankAt] in X. rewrite A in X.
     unfold project in X. cbn [pastEnd beginsAt Metadata.nearChange] in X.
     destruct (Nat.ltb _ _) eqn:T;[discriminate|].
     destruct (Nat.leb (b+length l) j) eqn:B.
     * rewrite cross_step in Y by exact B.
       pose proof (lower_bound _ _ _ _ _ _ Y) as Bound.
       destruct (from_index _ _ _ _ _ X) as [Z ->].
       eapply trans;[|exact Bound]. eapply trans;[|apply plus_left].
       apply PageSplice.plus_lt. apply (proj1 (PageSplice.plus_lt b _ _)).
       rewrite (split_order _ _ (proj1 (le_bool _ _) Z)). now apply PageSplice.opposite.
     * unfold lookupPlan in Y. cbn [instructions rankAt] in Y. rewrite B in Y.
       unfold project in Y. cbn [pastEnd beginsAt Metadata.nearChange] in Y.
       destruct (Nat.ltb (b+length l) (j+1)) eqn:Z;[discriminate|]. exact (direct_order _ _ _ _ _ _ _ L X Y).
Qed.
Theorem rank_order pos items plan cap i j x y:
 ascending pos (length items) -> i<j ->
 link pos items plan cap i=Some x ->link pos items plan cap j=Some y ->
 x<y.
Proof.
 intros A L X Y. unfold link in X,Y. apply result_rank in X as [B X]. apply result_rank in Y as [C Y].
 unfold ownership in X,Y. rewrite exact_rank in X,Y.
 pose proof (lookup_order plan cap 0 0 i j (pos x) (pos y) L X Y) as Q.
 destruct (Adjacent.before_or_at x y) as [R|R];[exact R|].
 destruct (Nat.eqb x y) eqn:E.
 - apply eqb_true in E. subst. exfalso. exact (no_cycle Q).
 - assert (D:y<x).
   { destruct (Adjacent.before_or_at y x) as [T|T];[assumption|].
     rewrite (both_way T R),self_equal in E. discriminate. }
   exfalso. exact (no_cycle (trans Q (PageSplice.weak (A _ _ D B)))).
Qed.
Print Assumptions rank_order.

Require DelimiterCuts ReceiptOrder FormulaReceiptsProgram FieldSequence.
Inductive Ordered:list nat->Prop :=
 | empty:Ordered []
 | visit i t:(forall j,DelimiterCuts.In j t -> i<j) ->Ordered t ->Ordered (i::t).
Lemma base_offset xs i :1<=offset xs i.
Proof. destruct xs,i;try constructor. apply (trans (b:=length t+1));[rewrite comm;apply plus_left|apply plus_left]. Qed.
Lemma ready pos items plan cap:
 ascending pos (length items) ->
 forall after c,Ordered after ->c<=S (length (encode items)) ->
 (forall j i,DelimiterCuts.In j after -> link pos items plan cap j=Some i -> c<=offset items i) ->
 Admitted items c (map (link pos items plan cap) after).
Proof.
 intros A after c O. revert c. induction O as [|j t before O IH];intros c B D;[constructor;exact B|].
 cbn [map]. destruct (link _ _ _ _ j) as [i|] eqn:E.
 - pose proof (proj1 (result_rank _ _ _ _ E)) as V. apply surviving;[exact V|exact (D j i (or_introl eq_refl) E)|].
   apply IH;[now apply cap_value|]. intros k m K M. apply increasing_offset.
   + exact (rank_order _ _ _ _ _ _ _ _ A (before k K) E M).
   + exact (proj1 (result_rank _ _ _ _ M)).
 - constructor. apply IH;[assumption|].
   intros k m H L. apply D with k;[right;assumption|assumption].
Qed.
Theorem emit_ordered pos items plan cap after :
 ascending pos (length items) ->Ordered after ->
 reflow pos items plan cap after=Some (encode (map (fun j=>inheritAt pos items plan j cap) after)).
Proof.
 intros A O. unfold reflow.
 pose proof (ready pos items plan cap A after 1 O (le_n_S _ _ (le_0_n _)) (fun j i _ _=>base_offset items i)) as Q.
 rewrite (flush_ready _ _ _ Q),emitted,association. reflexivity.
Qed.
Lemma from_receipts rs:forall lo hi,ReceiptOrder.ordered lo hi rs ->
 Ordered (map fst rs).
Proof.
 induction rs as [|[p r] t IH];intros lo hi O;[constructor|].
 destruct O as [_ [W R]]. constructor;[|exact (IH _ _ R)].
 intros j J.
 assert (K:forall xs,DelimiterCuts.In j (map fst xs) ->
     exists t:FormulaReceiptsProgram.Receipt,DelimiterCuts.In (j,t) xs).
 { induction xs as [|[x u] xs L];[contradiction|].
   intros [E|Q];[exists u;left;cbn [fst] in E;now rewrite E|]. destruct (L Q) as [v V]. exists v. now right. }
 destruct (K t J) as [v V]. pose proof (proj1 (ReceiptOrder.outside _ _ _ _ _ R V)) as Z.
 eapply trans;[|exact Z]. cbn [fst]. replace (S p) with (p+1) by now rewrite <-plus_n_Sm,<-plus_n_O.
 exact (plus_both (le_n _) W).
Qed.
Theorem formula_owners read fs tail pos items plan cap :
 ascending pos (length items) ->FieldSequence.separated fs tail ->
 let starts:=map fst (FieldSequence.receipts read fs tail) in
 reflow pos items plan cap starts=Some (encode (map (fun j=>inheritAt pos items plan j cap) starts)).
Proof.
 intros A Q starts. apply emit_ordered;[exact A|].
 exact (from_receipts _ _ _ (FieldSequence.ordered_row read fs tail Q)).
Qed.
Print Assumptions emit_ordered.
Print Assumptions formula_owners.

Fixpoint point (xs:list nat) n :=
 match xs,n with [],_=>0 | h::_,0=>h | _::t,S k=>point t k end.
Lemma present xs n :n<length xs ->DelimiterCuts.In (point xs n) xs.
Proof.
 revert n. induction xs;intros [|n] L;try solve [inversion L].
 - now left.
 - right. apply IHxs. now apply le_S_n.
Qed.
Lemma native_ranks xs:Ordered xs ->ascending (point xs) (length xs).
Proof.
 intro O. induction O as [|x xs H T IH];intros [|i] [|j] L R;
   try solve [inversion L|inversion R].
 - cbn [point]. apply H,present. now apply le_S_n.
 - exact (IH _ _ (le_S_n _ _ L) (le_S_n _ _ R)).
Qed.
Definition anchors read fs tail:=map fst (FieldSequence.receipts read fs tail).
Theorem both_scans read before oldTail after newTail items plan cap :
 FieldSequence.separated before oldTail ->FieldSequence.separated after newTail ->
 let old:=anchors read before oldTail in let fresh:=anchors read after newTail in
 length items=length old ->
 reflow (point old) items plan cap fresh=
 Some (encode (map (fun j=>inheritAt (point old) items plan j cap) fresh)) /\
 (forall j,inserted plan j ->inheritAt (point old) items plan j cap=absent) /\
 (forall pre value post j,items=pre++value::post ->
  point old (length pre)+1<=cap ->
  retained plan (point old (length pre)) j 1 ->
  inheritAt (point old) items plan j cap=value).
Proof.
 intros A B old fresh L.
 assert (S:ascending (point old) (length items)).
 { rewrite L. apply native_ranks. exact (from_receipts _ _ _ (FieldSequence.ordered_row read _ _ A)). }
 split;[exact (formula_owners _ _ _ _ _ _ _ S B)|].
 split;[intros;now apply inserted_default|].
 intros pre value post j E D R. subst items. exact (@surviving_spelling _ _ _ _ _ _ _ S D R).
Qed.
Lemma right_data xs i :
 wellDelimited xs -> field Metadata.top (lookup xs i).
Proof.
 revert i. induction xs;intros [|i] W;try solve [unfold absent;repeat split].
 - exact (proj1 W).
 - apply IHxs. exact (proj2 W).
Qed.
Lemma all_records pos xs plan cap:wellDelimited xs ->
 forall after,wellDelimited (map (fun j=>inheritAt pos xs plan j cap) after).
Proof.
 intros W after. induction after as [|j rest IH];[exact I|]. split;[|exact IH].
 unfold inheritAt,copy. destruct (ownerAt _ _ _);[now apply right_data|].
 unfold absent. repeat split.
Qed.
Theorem recover_fields pos items plan cap after revised :
 ascending pos (length items) ->Ordered after ->wellDelimited items ->
 reflow pos items plan cap after=Some revised ->
 forall x xs,map (fun j=>inheritAt pos items plan j cap) after=x::xs ->
 scanFields Metadata.top revised=rows x xs.
Proof.
 intros A O W R x xs E.
 pose proof (all_records pos items plan cap W after) as F. rewrite E in F.
 rewrite (emit_ordered pos items plan cap after A O),E in R.
 injection R as <-. exact (@all_items x xs F).
Qed.
Print Assumptions both_scans.
Print Assumptions recover_fields.

(* Bind the two calls of starts() to the pre- and post-publication body
   rather than accepting two unrelated anchor lists. On an empty result
   the C++ branch removes the comment only, preserving the separator. *)
Require CellShieldProgram.
Definition revise plan cap f oldStarts newStarts payload :=
 match newStarts with
 | []=>Some (left f++tail f)
 | _=>option_map (fun data=>left f++header (maths f)++data++suffix++tail f)
       (reflow (point oldStarts) payload plan cap newStarts)
 end.
Definition actualRecords data :=
 let r:=scanFields Metadata.top data in headRow r::tailRows r.
Lemma scanned_bytes data:encode (actualRecords data)=data.
Proof.
 unfold actualRecords. pose proof (exact_lexemes data Metadata.top) as E.
 destruct (scanFields _ _) as [a t]. exact E.
Qed.
Theorem reconcile_formula read plan cap g f (segments:Text->list CellShieldProgram.Field*Text):
 proposal (positions plan cap) (before plan) (after plan)=Some (g,f) ->
 maths f=true ->
 let xs:=fst (segments (body g)) in let xt:=snd (segments (body g)) in
 let ys:=fst (segments (body f)) in let yt:=snd (segments (body f)) in
 FieldSequence.separated xs xt ->FieldSequence.separated ys yt ->
 let old:=anchors read xs xt in let new:=anchors read ys yt in
 exists sep data,
  after plan=body f++sep++header true++data++suffix++tail f /\
  records f=91::data++[93] /\
  let items:=actualRecords data in
  length items=length old ->
  let transferred:=map (fun j=>inheritAt (point old) items plan j cap) new in
  let revised:=revise plan cap f old new items in
  (match new with
   | []=>revised=Some (body f++sep++tail f)
   | _=>revised=Some (body f++sep++header true++encode transferred++suffix++tail f)
   end) /\
  (forall j,inserted plan j ->inheritAt (point old) items plan j cap=absent) /\
  (forall x t,wellDelimited items ->transferred=x::t ->
     scanFields Metadata.top (encode transferred)=rows x t).
Proof.
 intros H math xs xt ys yt A B old new.
 destruct (both_readers _ _ _ _ _ H) as [_ [_ [_ [[E [[sep G] [data [D V]]]] _]]]].
 exists sep,data. split;[now rewrite E,G,D,math,<-!app_assoc|]. split;[exact V|].
 intros items L versions result.
 destruct (both_scans read xs xt ys yt items plan cap A B L) as [R [U _]].
 fold old new in R. fold versions in R. split.
 - unfold result,revise. rewrite G,math.
   destruct new as [|j t];[now rewrite <-app_assoc|]. rewrite R. cbn [option_map]. now rewrite <-app_assoc.
 - split;[exact U|]. intros x t W F. rewrite F. apply all_items.
   pose proof (all_records (point old) items plan cap W new) as K.
   fold versions in K. now rewrite F in K.
Qed.
Print Assumptions reconcile_formula.
