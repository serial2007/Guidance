(* The same raw text, including an arbitrary number of U+FFFC units,
   is insufficient permission to destroy a local drag source. Prove
   extensional agreement of both observations with the frozen selection. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Operations StringEditor Rank Balance Bridge NativeEdit
 Kernel Selection Restriction Damage InputMethod IMEProgram DropKernel DropProgram DropOwnership.
Require QtSliceProgram QtSlices Adjacent.

Lemma values x y: Operations.same x y=true <-> x=y.
Proof.
 split;[|intros ->;apply equal_value].
 revert y. induction x as [|c t IH];intros [|d u] E;try discriminate;[reflexivity|].
 apply andb_iff in E as [C T]. apply eqb_true in C. apply IH in T. now subst.
Qed.
Lemma mark_lists xs:forall ys,sameMarks xs ys=true <->xs=ys.
Proof.
 induction xs as [|[a b v] t IH];intros [|[c d w] u];try solve [intuition discriminate|now split].
 cbn [sameMarks beginAt endAt format].
 rewrite !andb_iff,values,IH. split.
 - intros [[[A B] V] T]. apply eqb_true in A,B. now subst.
 - intro E. injection E as -> -> -> ->. now rewrite !self_equal.
Qed.
Definition covers p r:=andb (Nat.leb (beginAt r) p) (Nat.ltb p (endAt r)).
Definition paint p r acc:=if covers p r then format r::acc else acc.
Fixpoint at_ p rs: list Text:=match rs with []=>[]|h::t=>paint p h (at_ p t) end.
Lemma on_range p a b v:covers p (mark a b v)=true <->a<=p /\ p<b.
Proof. unfold covers,Nat.ltb,lt. cbn [beginAt endAt]. now rewrite andb_iff,<-!le_bool. Qed.
Definition proper xs:=match xs with []=>True|h::_=>beginAt h<endAt h end.
Lemma appended a b v xs:proper xs ->proper (addMark a b v xs).
Proof.
 intro H. unfold addMark. destruct (Nat.leb b a) eqn:G;[exact H|].
 assert (B:a<b).
 { destruct (Adjacent.before_or_at a b) as [K|K];[exact K|apply le_bool in K;congruence]. }
 destruct xs as [|h t];[exact B|]. destruct (andb _ _) eqn:E;[|exact B].
 apply andb_iff in E as [E _]. apply eqb_true in E.
 subst a. exact (trans H (le_S_n _ _ (le_S _ _ B))).
Qed.
Lemma add_unit p a b v xs:proper xs ->
 at_ p (addMark a b v xs)=paint p (mark a b v) (at_ p xs).
Proof.
 intro H. unfold addMark. destruct (Nat.leb b a) eqn:G.
 - unfold paint. destruct (covers _ _) eqn:C;[|reflexivity].
   apply on_range in C as [L R]. apply le_bool in G.
   exfalso. exact (no_cycle (trans R (trans G L))).
 - destruct xs as [|[x y w] t];[reflexivity|].
   cbn [beginAt endAt format]. destruct (andb _ _) eqn:T;[|reflexivity].
   apply andb_iff in T as [A B]. apply eqb_true in A. apply values in B. subst y w.
   cbn [at_]. unfold paint,covers. cbn [beginAt endAt format].
   change (x<a) in H.
   destruct (Nat.leb a p) eqn:E.
   + assert (K:Nat.ltb p a=false).
     { destruct (Nat.ltb p a) eqn:Z;[|reflexivity]. apply le_bool in E,Z.
       exfalso. exact (no_cycle (trans Z E)). }
     apply le_bool in E. assert (X:x<=p) by exact (trans (le_S_n _ _ (le_S _ _ H)) E).
     rewrite K,(proj1 (le_bool _ _) X). reflexivity.
   + destruct (Adjacent.before_or_at p a) as [A|A];[|apply le_bool in A;congruence].
     destruct (Adjacent.before_or_at a b) as [B|B];[|apply le_bool in B;congruence].
     assert (P:p<b) by exact (trans A (le_S_n _ _ (le_S _ _ B))).
     unfold Nat.ltb. now rewrite (proj1 (le_bool _ _) A),(proj1 (le_bool _ _) P).
Qed.
Fixpoint layers p (rs:list Mark) acc:=match rs with
 | []=>acc|h::t=>layers p t (paint p h acc) end.
Theorem covered_positions p xs:forall acc,proper acc ->
 at_ p (capture xs acc)=layers p xs (at_ p acc).
Proof.
 induction xs as [|[a b v] xs IH];intros acc H;[reflexivity|].
 cbn [capture layers beginAt endAt format]. rewrite IH by now apply appended.
 now rewrite add_unit.
Qed.
Definition sameContent a b:=
 raw a=raw b /\ forall p,layers p (observed a) []=layers p (observed b) [].
Theorem confirmed a b :matches a b=true ->valid a=true /\ valid b=true /\ sameContent a b.
Proof.
 unfold matches. rewrite !andb_iff,values,mark_lists. intros [[[A B] R] G].
 split;[exact A|]. split;[exact B|]. split;[exact R|].
 intro p. pose proof (f_equal (at_ p) G) as H.
 now rewrite !covered_positions in H by exact I.
Qed.
Print Assumptions confirmed.

Lemma distance a b: a<=b -> a+(b-a)=b.
Proof. intro E. apply split_order,le_bool,E. Qed.
Lemma shifted_cut a z p cursor x y:
 follows a z p cursor x y=true ->
 let delta:=cursor-p in
 (p<a /\ x=a+delta /\ y=z+delta) \/ (z<p /\ x=a /\ y=z).
Proof.
 unfold follows. intro H. apply andb_iff in H as [_ H]. cbv zeta.
 destruct (Nat.ltb p a) eqn:P.
 - apply andb_iff in H as [H Y]. apply andb_iff in H as [H X].
   apply andb_iff in H as [L R]. apply le_bool in L,R,P. apply eqb_true in X,Y.
   left. now rewrite <-X at 1;rewrite <-Y at 1;rewrite !distance by assumption.
 - apply andb_iff in H as [H Y]. apply andb_iff in H as [L X].
   apply le_bool in L. apply eqb_true in X,Y. auto.
Qed.
Theorem complete_move a z p k x y prior current placed:
 complete a z p (p+k) x y prior current placed=true ->
 sameContent prior current /\ sameContent prior placed /\
 (p<a /\ x=a+k /\ y=z+k \/ z<p /\ x=a /\ y=z).
Proof.
 unfold complete. intro H. apply andb_iff in H as [H P]. apply andb_iff in H as [F C].
 destruct (confirmed _ _ P) as [_ [_ R]]. destruct (confirmed _ _ C) as [_ [_ S]].
 apply shifted_cut in F. rewrite sub_plus in F. auto.
Qed.
Lemma width_after a z k: z+k-(a+k)=z-a.
Proof.
 rewrite (comm z k),(comm a k). induction k;[reflexivity|exact IHk].
Qed.

Theorem move_or_rollback left right a z x y prior current placed:
 let old:=left++right in let p:=length left in let v:=raw placed in
 v<>[] -> raw prior=selected old a (z-a) ->
 let result:=observedFinish old a z p (p+length v) x y prior current placed in
 (result=(true,moved old a z p v) /\ result=finish old a z p v (p+length v) /\
   sameContent prior current /\ sameContent prior placed) \/
 result=(false,old).
Proof.
 intros old p v N A result.
 assert (L:length (splice old p 0 v)=length old+length v) by apply count_insert.
 unfold result,observedFinish. fold v. rewrite L,(@ack_growth _ _ p (nonempty N)).
 destruct (complete _ _ _ _ _ _ _ _ _) eqn:C.
 - destruct (complete_move _ _ _ _ _ _ _ _ _ C) as [R [T K]].
   assert (B:v=selected old a (z-a)) by exact (eq_trans (eq_sym (proj1 T)) A).
   assert (D:Operations.same v (selected old a (z-a))=true) by now apply values.
   assert (E:splice (splice old p 0 v) x (y-x) []=moved old a z p v).
   { unfold moved. destruct K as [[P [-> ->]]|[P [-> ->]]].
     - unfold Nat.ltb. rewrite (proj1 (le_bool _ _) P),width_after. reflexivity.
     - destruct (Nat.ltb p a) eqn:F;[|reflexivity].
       apply le_bool in F. assert (U:a<=z).
       { destruct (Adjacent.before_or_at z a) as [V|V];[|exact V].
         exfalso. apply N. rewrite B. assert (J:z-a=0).
         { clear -V. revert a V. induction z;intros [|a] V;try reflexivity;[inversion V|].
           exact (IHz _ (le_S_n _ _ V)). }
         now rewrite J. }
       exfalso. exact (no_cycle (trans F (trans U (le_S_n _ _ (le_S _ _ P))))). }
   left. rewrite E. split;[reflexivity|]. split;[|auto].
   unfold finish. now rewrite L,(@ack_growth _ _ p (nonempty N)),D.
 - right. f_equal. unfold old,p. now rewrite empty_owner,write_exact.
Qed.
Print Assumptions move_or_rollback.

(* At the real command boundary it is the old Qt read, not a caller-
   provided fragment spelling, which identifies the source units. *)
Definition readSelection paragraph blocks a z flags fs:=
 view flags (QtSliceProgram.boundedRead paragraph blocks a (z-a)) fs.
Theorem native_move paragraph blocks a z flags fs p x y current placed:
 let old:=QtSliceProgram.wholeRead paragraph blocks in
 let prior:=readSelection paragraph blocks a z flags fs in
 let delivered:=raw placed in
 a<=z -> z<=length (QtSliceProgram.wire blocks)-1 -> p<=length old ->
 delivered<>[] ->
 let result:=observedFinish old a z p (p+length delivered) x y prior current placed in
 (result=(true,moved old a z p delivered) /\
   result=finish old a z p delivered (p+length delivered) /\
   sameContent prior current /\ sameContent prior placed) \/
 result=(false,old).
Proof.
 intros old prior delivered L R U V result.
 pose proof (move_or_rollback (firstn p old) (skipn p old) a z x y prior current placed) as K.
 cbv zeta in K. rewrite take_drop,(Reload.keep_length _ _ (proj1 (le_bool _ _) U)) in K.
 apply K;[exact V|].
 unfold prior,readSelection. cbn [raw]. apply QtSlices.bounded_equals_bulk.
 now rewrite distance by assumption.
Qed.
Theorem different_payload_kept left right a z x y prior current placed :
 let old:=left++right in let p:=length left in let v:=raw placed in
 v<>[] -> raw prior=selected old a (z-a) ->
 (~sameContent prior current \/ ~sameContent prior placed) ->
 observedFinish old a z p (p+length v) x y prior current placed=(false,old).
Proof.
 intros old p v H E D. destruct (move_or_rollback left right a z x y prior current placed H E)
   as [[_ [_ [X Y]]]|R];[tauto|exact R].
Qed.
Print Assumptions native_move.
Print Assumptions different_payload_kept.

(* Every accepted coverage is gapless. An interval can have several
   layers, but it must always contribute its primary format. *)
Inductive Partition : nat->nat->list Coverage->Prop:=
 | endHere z: Partition z z []
 | nextSpan h t z:low h<high h -> Partition (high h) z t ->
    Partition (low h) z (h::t).
Theorem exact_walk xs base:forall p z ms,
 collect base p z xs=Some ms <->
 Partition p z xs /\ ms=flat_map (emit base) xs.
Proof.
 induction xs as [|h t IH];intros p z ms;cbn [collect flat_map].
 - split.
   + destruct (Nat.eqb p z) eqn:B;[|discriminate].
     apply eqb_true in B. intro H. injection H as <-. subst;split;constructor.
   + intros [G ->]. inversion G;subst. now rewrite self_equal.
 - split.
   + destruct (andb _ _) eqn:E;[|discriminate].
     destruct (collect _ _ _ _) as [tail|] eqn:K;[|discriminate].
     intro H. injection H as <-. apply andb_iff in E as [A B].
     apply eqb_true in A. apply le_bool in B. apply IH in K as [T ->]. subst p.
     split;[now constructor|reflexivity].
   + intros [G ->]. inversion G as [|r rs y A B];subst.
     rewrite self_equal. unfold Nat.ltb. rewrite (proj1 (le_bool _ _) A).
     rewrite (proj2 (IH _ _ _) (conj B eq_refl)). reflexivity.
Qed.
Lemma layers_app xs p ys acc:
 layers p (xs++ys) acc=layers p ys (layers p xs acc).
Proof. revert acc. induction xs;intros acc;[reflexivity|apply IHxs]. Qed.
Lemma stays_nonempty xs p : forall acc,acc<>[] ->layers p xs acc<>[].
Proof.
 induction xs as [|m t IH];intros acc N;[exact N|].
 cbn [layers]. apply IH. unfold paint. destruct (covers _ _);[discriminate|assumption].
Qed.
Lemma relative base:forall a b i,base<=a ->a<=i ->i<b ->
 a-base<=i-base /\ i-base<b-base.
Proof.
 induction base as [|base IH];intros a b i L R X.
 - destruct a,b,i;cbn;auto.
 - destruct a,b,i;try solve [inversion L|inversion X|inversion R].
   exact (IH _ _ _ (le_S_n _ _ L) (le_S_n _ _ R) (le_S_n _ _ X)).
Qed.
Theorem no_holes xs p z : Partition p z xs ->
 forall base i acc,base<=p ->p<=i ->i<z ->
 layers (i-base) (flat_map (emit base) xs) acc<>[].
Proof.
 intro H. induction H as [z|h t z B P IH];intros base i acc L R U.
 - exfalso. exact (no_cycle (trans U R)).
 - cbn [flat_map]. rewrite layers_app.
   destruct (Adjacent.before_or_at i (high h)) as [X|X].
   + apply stays_nonempty. unfold emit at 1. cbn [map layers].
     apply stays_nonempty. unfold paint.
     assert (Q:low h-base<=i-base /\ i-base<high h-base)
       by (now apply relative).
     rewrite (proj2 (on_range _ _ _ (primary h)) Q). discriminate.
   + apply IH;[exact (trans L (le_S_n _ _ (le_S _ _ B)))|exact X|exact U].
Qed.
Theorem checked_move a z p k x y units fs current placed :
 let prior:=checkedSelection a z units fs in
 complete a z p (p+k) x y prior current placed=true ->
 Partition a z fs /\ length units=z-a /\
 (p<a /\ x=a+k /\ y=z+k \/ z<p /\ x=a /\ y=z) /\
 raw current=units /\ raw placed=units /\
 forall i,a<=i -> i<z ->
 let attrs:=layers (i-a) (flat_map (emit a) fs) [] in
 attrs<>[] /\ layers (i-a) (observed placed) []=attrs /\
              layers (i-a) (observed current) []=attrs.
Proof.
 intros prior H. destruct (complete_move _ _ _ _ _ _ _ _ _ H) as [[R S] [[P Q] K]].
 unfold complete in H. apply andb_iff in H as [_ G].
 destruct (confirmed _ _ G) as [V _].
 unfold prior,checkedSelection in V,S,Q,P,R.
 destruct (collect _ _ _ _) as [ms|] eqn:E;[|discriminate].
 apply exact_walk in E as [B ->]. cbn [valid] in V. apply eqb_true in V.
 split;[exact B|]. split;[exact V|]. split;[exact K|]. split;[now symmetry|].
 split;[now symmetry|]. intros i L U attrs. split.
 - exact (no_holes _ _ _ B a i [] (le_n _) L U).
 - split;[symmetry;apply Q|symmetry;apply S].
Qed.
Print Assumptions exact_walk.
Print Assumptions no_holes.
Print Assumptions checked_move.
