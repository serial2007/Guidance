(* One theorem per page, quantified over arbitrary child streams. The
   induction over height uses only the summary and the two child answers.
   No density assumption: a sparse page may have holes or no originals. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor Selection Restriction Rank
 Balance Bridge NativeRank BoundarySearch Metadata OwnerKernel OwnerPath QtOwnership
 ColumnKernel PageProgram.
Set Implicit Arguments.
Fixpoint ranges a b (rs:list Run) :=
 match rs with
 | []=>a<=b
 | r::tail=>a<=live r /\ 0<width r /\ ranges (nowEnd r) b tail end.
Fixpoint valid a (ss:list Slot):Prop :=
 match ss with
 | []=>True
 | h::tail=>a<=startPage h /\ startPage h<endPage h /\
    ranges (startPage h) (endPage h) (runs h) /\ valid (endPage h) tail end.
Lemma relax {a b rs} : ranges a b rs -> forall {x}, x<=a -> ranges x b rs.
Proof.
 destruct rs as [|r t];cbn [ranges];intros H x X;[exact (trans X H)|].
 destruct H as [H K]. split;[exact (trans X H)|exact K].
Qed.
Lemma range_join rs : forall {a b c more},
 ranges a b rs -> ranges b c more -> ranges a c (rs++more).
Proof.
 induction rs as [|r t IH];intros a b c more R T;[exact (relax T R)|].
 destruct R as [H [W R]]. split;[exact H|]. split;[exact W|exact (IH _ _ _ _ R T)].
Qed.
Lemma as_page ss : forall {a}, valid a ss -> ranges a (ending ss a) (flatten ss).
Proof.
 induction ss as [|h ss IH];intros a V;[apply le_n|].
 destruct V as [A [B [C D]]]. exact (range_join (runs h) (relax C A) (IH _ D)).
Qed.
Theorem summarize h t a :
 valid a (h::t) ->
 ranges (startPage (page (h::t))) (endPage (page (h::t))) (runs (page (h::t))).
Proof.
 intros [_ [B [C D]]]. exact (range_join (runs h) C (as_page t D)).
Qed.
Lemma count_exact ss : originals ss=length (flatten ss).
Proof. induction ss as [|h ss IH];[reflexivity|]. cbn [originals flatten]. now rewrite IH,length_app. Qed.
Lemma width_end r : 0<width r -> live r<nowEnd r.
Proof.
 intro W. pose proof (plus_both (le_n (live r)) W) as E.
 rewrite <-plus_n_Sm,<-plus_n_O in E. exact E.
Qed.
Lemma endpoint {a b rs} : ranges a b rs -> a<=b.
Proof.
 revert a. induction rs as [|r t IH];intros a H;[exact H|].
 destruct H as [L [W R]]. exact (trans L (trans (plus_left _ _) (IH _ R))).
Qed.
Lemma none_left p a b rs : ranges a b rs -> p<=a -> inspect true p rs=None.
Proof.
 revert a. induction rs as [|r t IH];intros a H P;[reflexivity|].
 destruct H as [L [W R]]. pose proof (trans P L) as D.
 cbn [inspect earlier]. rewrite (less_false _ _ (proj1 (le_bool _ _) D)).
 exact (IH _ R (trans D (plus_left _ _))).
Qed.
Lemma none_right p a b rs : ranges a b rs -> b<=p -> inspect false p rs=None.
Proof.
 revert a. induction rs as [|r t IH];intros a H P;[reflexivity|].
 destruct H as [L [W R]]. pose proof (trans (endpoint R) P) as D.
 cbn [inspect earlier]. unfold nowEnd in D. rewrite (less_false _ _ (proj1 (le_bool _ _) D)).
 exact (IH _ R P).
Qed.
Lemma prefer_empty d x : prefer d x None=x.
Proof. now destruct x. Qed.
Lemma inspect_join d p l r :
 inspect d p (l++r)=prefer d (inspect d p l) (inspect d p r).
Proof.
 induction l as [|x l IH];[reflexivity|]. cbn [app inspect]. rewrite IH.
 destruct (earlier _ _ _ _), (inspect d p l),(inspect d p r),d;reflexivity.
Qed.
Lemma whole d p ss : walk d p ss=inspect d p (flatten ss).
Proof.
 induction ss as [|h t IH];[reflexivity|]. cbn [walk flatten]. now rewrite IH,inspect_join.
Qed.
Fixpoint skipped p ss :=
 match ss with []=>0 | h::t=>if Nat.leb (endPage h) p then S (skipped p t) else 0 end.
Lemma all_later ss : forall {a p} i, valid a ss -> p<=a -> i<length ss ->
 Nat.leb (pastAt ss i) p=false.
Proof.
 induction ss as [|h t IH];intros a p i V L I;[inversion I|].
 destruct V as [A [B [C D]]]. pose proof (trans L A) as E.
 destruct i.
 - cbn [pastAt]. destruct (Nat.leb (endPage h) p) eqn:N;[|reflexivity].
   apply le_bool in N. exfalso. exact (no_cycle (trans B (trans N E))).
 - exact (IH _ _ i D (trans E (le_S_n _ _ (le_S _ _ B))) (le_S_n _ _ I)).
Qed.
Lemma cut ss : forall {a} p,valid a ss ->
 cutAt (fun i=>Nat.leb (pastAt ss i) p) 0 (length ss) (skipped p ss).
Proof.
 induction ss as [|h t IH];intros a p V.
 - split;[apply le_n|]. split;[apply le_n|]. intros i _ I;inversion I.
 - destruct V as [A [B [C D]]]. destruct (IH _ p D) as [_ [H F]].
   split;[apply le_0_n|]. cbn [skipped length].
   destruct (Nat.leb (endPage h) p) eqn:E.
   + split;[now apply le_n_S|]. intros [|i] _ I;[exact E|].
     exact (F _ (le_0_n i) (le_S_n _ _ I)).
   + split;[apply le_0_n|]. intros [|i] _ I;[exact E|].
     assert (K:p<=endPage h).
     { destruct (Nat.ltb p (endPage h)) eqn:U.
       - apply le_bool in U. exact (le_S_n _ _ (le_S _ _ U)).
       - apply less_true in U. congruence. }
     exact (all_later t D K (le_S_n _ _ I)).
Qed.
Theorem binary_search a ss p : valid a ss -> lower ss p=Some (skipped p ss).
Proof.
 intro V. unfold lower. apply partition_cut;[exact (cut ss p V)|].
 destruct (length ss);apply le_n.
Qed.
Lemma clip_last (ss:list Slot) : forall i,visibleSlots true ss i=firstn (S i) ss.
Proof.
 unfold visibleSlots. induction ss as [|h t IH];intros [|i];try reflexivity.
 destruct t as [|k t];[reflexivity|]. cbn [length Nat.min Nat.sub firstn] in *.
 f_equal. specialize (IH i). destruct (length t);exact IH.
Qed.
Lemma skip_right ss : forall a p, valid a ss ->
 walk false p (skipn (skipped p ss) ss)=walk false p ss.
Proof.
 induction ss as [|h t IH];intros a p V;[reflexivity|].
 destruct V as [A [B [C D]]]. cbn [skipped]. destruct (Nat.leb (endPage h) p) eqn:E;[|reflexivity].
 apply le_bool in E. cbn [skipn walk]. rewrite (@none_right _ _ _ _ C E). exact (IH _ _ D).
Qed.
Lemma skip_left ss : forall a p, valid a ss ->
 walk true p (firstn (S (skipped (p-1) ss)) ss)=walk true p ss.
Proof.
 induction ss as [|h t IH];intros a p V;[reflexivity|].
 destruct V as [A [B [C D]]]. cbn [skipped].
 destruct (Nat.leb (endPage h) (p-1)) eqn:E.
 - cbn [walk firstn]. f_equal. exact (IH _ _ D).
 - assert (L:p<=endPage h).
   { destruct p;[apply le_0_n|]. cbn [Nat.sub] in E.
     destruct (Nat.ltb p (endPage h)) eqn:Z.
     - apply le_bool in Z. exact Z.
     - apply less_true in Z. destruct p;cbn [Nat.sub] in E;congruence. }
   cbn [firstn walk]. rewrite (whole true p t).
   rewrite (@none_left _ _ _ _ (as_page t D) L). reflexivity.
Qed.
Theorem descent ss : forall a p d, valid a ss ->
 descend d p ss=inspect d p (flatten ss).
Proof.
 intros a p d V. unfold descend. rewrite count_exact.
 destruct (Nat.eqb _ _) eqn:N.
 - apply eqb_true in N. destruct (flatten ss);[reflexivity|discriminate].
 - destruct ss as [|h t];[discriminate|]. pose proof (@summarize h t a V) as R.
   destruct d.
   + destruct (Nat.leb p (startPage _)) eqn:J.
     * apply le_bool in J. symmetry. exact (@none_left _ _ _ _ R J).
     * rewrite (@binary_search _ _ _ V),clip_last,(@skip_left _ _ _ V),whole. reflexivity.
   + destruct (Nat.leb (endPage _) p) eqn:J.
     * apply le_bool in J. symmetry. exact (@none_right _ _ _ _ R J).
     * rewrite (@binary_search _ _ _ V). unfold visibleSlots. rewrite (@skip_right _ _ _ V),whole. reflexivity.
Qed.
Lemma canonical rs : forall a b p prior, ranges a b rs ->
 neighbours p rs prior=
 (prefer true prior (inspect true p rs), inspect false p rs).
Proof.
 induction rs as [|r rs IH];intros a b p prior R.
 - cbn. now rewrite prefer_empty.
 - destruct R as [A [B C]]. cbn [neighbours inspect earlier].
   destruct (Nat.ltb p (live r+width r)) eqn:J.
   + apply le_bool in J. rewrite (@none_left _ _ _ _ C (le_S_n _ _ (le_S _ _ J))).
     destruct (Nat.ltb (live r) p),prior,(inspect false p rs);reflexivity.
   + rewrite (IH _ _ _ _ C). destruct (Nat.ltb (live r) p),prior,(inspect true p rs);reflexivity.
Qed.
Lemma all_positive rs : forall a b,ranges a b rs -> positive rs.
Proof.
 induction rs;intros x y R;[exact I|].
 destruct R as [_ [W T]]. split;[exact W|exact (IHrs _ _ T)].
Qed.
Theorem tree_neighbours ss a p : valid a ss ->
 (descend true p ss,descend false p ss)=neighbours p (flatten ss) None.
Proof.
 intro V. rewrite (@descent ss a p true V),(@descent ss a p false V).
 rewrite (@canonical _ _ _ p None (as_page ss V)). reflexivity.
Qed.
Definition nativeGap n m p ss:=
 if Nat.leb p m then
 let a:=descend true p ss in let b:=descend false p ss in
 let start:=previousEnd nowEnd a in let stop:=nextStart live m b in
 let l:=previousEnd oldEnd a in let r:=nextStart original n b in
 if bounds start stop p l r n then Some (gap l (r-l) start (stop-start)) else None
 else None.
Theorem tree_gap ss a n m p : valid a ss ->
 nativeGap n m p ss=gapAt n m p (flatten ss).
Proof.
 intro V. unfold gapAt,nativeGap. rewrite <-(@tree_neighbours ss a p V).
 destruct (descend true p ss),(descend false p ss);reflexivity.
Qed.
Definition treeReceipt n m ss p k :=
 match nativeGap n m p ss with
 | Some g=>if receives (nowStart g) (added g) p k then
    if andb (Nat.eqb (added g) 0) (Nat.eqb (removed g) 0) then None else Some g
   else None
 | None=>None end.
Theorem bound_in_tree n m ss a p k g : valid a ss -> treeReceipt n m ss p k=Some g ->
 exists pre post left right,
    flatten ss=pre++post /\ Passed p None pre left /\
    (match right with None=>post=[] | Some r=>exists tail,post=r::tail /\ p<=live r end) /\
    oldStart g=previousEnd oldEnd left /\ oldStart g+removed g=nextStart original n right /\
    nowStart g=previousEnd nowEnd left /\ nowStart g+added g=nextStart live m right /\
    oldStart g+removed g<=n /\ nowStart g<=p /\ p+k<=nowStart g+added g.
Proof.
 intro V. unfold treeReceipt. rewrite (@tree_gap ss a n m p V).
 apply (@bound_to_original n m p k (flatten ss) g). exact (@all_positive _ _ _ (as_page ss V)).
Qed.
Print Assumptions binary_search.
Print Assumptions bound_in_tree.
