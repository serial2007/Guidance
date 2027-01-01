(* Projection of an update on the surviving source units. Unlike a diff,
   this relation contains no comparison of payload. It quantifies over all
   offsets inside a piece, including equal substrings and holes. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Operations Rendering NativeEdit StringEditor Selection Restriction
  Rank Balance Bridge SparseReplay Damage OwnerPath PageProgram QtOwnership PageSearch PageUpdate.
Set Implicit Arguments.
Definition maps r i o :=
 exists k,k<width r /\ i=live r+k /\ o=original r+k.
Fixpoint owns rs i o :=
 match rs with []=>False | r::tail=>maps r i o \/ owns tail i o end.
Lemma ownership a b i o : owns (a++b) i o <-> owns a i o \/ owns b i o.
Proof.
 induction a as [|r a IH];cbn [app owns];[split;intuition|].
 rewrite IH. split;intuition.
Qed.
Lemma plus_lt a b c : a+b<a+c <-> b<c.
Proof.
 unfold lt. rewrite plus_n_Sm. split;[apply strip_base|apply plus_both,le_n].
Qed.
Lemma zero_sub a b : a<=b -> a-b=0.
Proof.
 revert b. induction a;intros [|b] L;try reflexivity;[inversion L|].
 apply IHa,le_S_n,L.
Qed.
Lemma opposite a b : Nat.leb a b=false -> b<a.
Proof.
 intro H. destruct (Nat.ltb b a) eqn:D;[apply le_bool,D|].
 apply less_true in D. congruence.
Qed.
Lemma weak a b : a<b -> a<=b.
Proof. intro L. exact (le_S_n _ _ (le_S _ _ L)). Qed.
Lemma separate a b : a<b -> b<=a -> False.
Proof. intros L R. exact (no_cycle (trans L R)). Qed.
Lemma single r i o : owns [r] i o <-> maps r i o.
Proof. cbn [owns]. split;intuition. Qed.
Lemma mapped_bounds r i o : maps r i o -> live r<=i /\ i<nowEnd r.
Proof.
 intros [k [H [-> ->]]]. split;[apply plus_left|apply plus_lt,H].
Qed.
Lemma left_exact p r i o :
 owns (leftPart p r) i o <-> maps r i o /\ i<p.
Proof.
 unfold leftPart. destruct (Nat.leb _ _) eqn:B.
 - apply le_bool in B. rewrite single. split;[|intros [];assumption].
   intro M. split;[exact M|]. exact (trans (proj2 (mapped_bounds M)) B).
 - apply opposite in B. destruct (Nat.ltb _ _) eqn:L.
   + apply le_bool in L. rewrite single. unfold maps,slice. cbn [width live original].
     rewrite <-!plus_n_O. pose proof (split_order _ _ (proj1 (le_bool _ _) (weak L))) as K.
     split.
     * intros [k [H [-> ->]]]. apply (proj2 (plus_lt (live r) _ _)) in H. rewrite K in H.
       split;[exists k;repeat split;apply (proj1 (plus_lt (live r) _ _))|exact H].
       exact (trans H (weak B)).
     * intros [[k [H [-> ->]]] D]. exists k. repeat split.
       apply (proj1 (plus_lt (live r) _ _)). now rewrite K.
   + apply less_true,le_bool in L. split;[contradiction|].
     intros [M D]. exact (separate D (trans L (proj1 (mapped_bounds M)))).
Qed.
Definition moved stop start (r:Run) i o :=
 exists d,i=start+d /\ maps r (stop+d) o.
Lemma move_exact stop start r i o :
 owns (shiftPart stop start r) i o <-> moved stop start r i o.
Proof.
 unfold shiftPart,moved. destruct (Nat.leb _ _) eqn:B.
 - apply le_bool in B. split;[contradiction|]. intros [d [_ M]].
   exact (separate (proj2 (mapped_bounds M)) (trans B (plus_left _ _))).
 - apply opposite in B. rewrite single. unfold maps,slice. cbn [live original width].
   destruct (le_choice (live r) stop) as [L|L].
   + pose proof (split_order _ _ (proj1 (le_bool _ _) L)) as E. rewrite E.
     rewrite (zero_sub (le_n stop)),<-plus_n_O.
     set (k:=stop-live r) in *. assert (K:k<width r).
     { apply (proj1 (plus_lt (live r) _ _)). now rewrite E. }
     pose proof (split_order _ _ (proj1 (le_bool _ _) (weak K))) as Z.
     split.
     * intros [d [H [-> ->]]]. exists d. split;[reflexivity|]. exists (k+d).
       rewrite !assoc,E. repeat split. rewrite <-Z. apply plus_lt,H.
     * intros [d [-> [j [H [P ->]]]]]. rewrite <-E,<-assoc in P.
       apply (f_equal (fun x=>x-live r)) in P. cbn beta in P. rewrite !sub_plus in P. subst j.
       exists d. rewrite assoc. repeat split. apply (proj1 (plus_lt k _ _)). now rewrite Z.
   + rewrite (zero_sub L),<-!plus_n_O. replace (width r-0) with (width r) by now destruct (width r).
     pose proof (split_order _ _ (proj1 (le_bool _ _) L)) as E.
     split.
     * intros [j [H [-> ->]]]. exists (live r-stop+j). rewrite !assoc,E.
       split;[reflexivity|]. exists j. auto.
     * intros [d [-> [j [H [P ->]]]]]. exists j. repeat split;try assumption.
       rewrite <-assoc. f_equal. apply (f_equal (fun x=>x-stop)) in P. cbn beta in P.
       rewrite sub_plus in P. rewrite P. replace (live r+j-stop) with (live r-stop+j).
       -- reflexivity.
       -- rewrite <- (sub_plus stop (live r-stop+j)) at 1. now rewrite assoc,E.
Qed.
Lemma front p rs i o :
 owns (flat_map (leftPart p) rs) i o <-> owns rs i o /\ i<p.
Proof.
 induction rs as [|r rs IH];[cbn;intuition|].
 cbn [flat_map owns]. rewrite ownership,left_exact,IH. intuition.
Qed.
Lemma back stop start rs i o :
 owns (flat_map (shiftPart stop start) rs) i o <->
 exists d,i=start+d /\ owns rs (stop+d) o.
Proof.
 induction rs as [|r rs IH];[cbn;split;[contradiction|intros [? [_ H]];exact H]|].
 cbn [flat_map owns]. rewrite ownership,move_exact,IH. unfold moved.
 split.
 - intros [[d [D H]]|[d [D H]]];exists d;auto.
 - intros [d [D [H|H]]];[left|right];exists d;auto.
Qed.
Theorem retained_iff p n m rs i o :
 owns (project p n m rs) i o <->
 (owns rs i o /\ i<p) \/ (exists d,i=p+m+d /\ owns rs (p+n+d) o).
Proof. unfold project. now rewrite ownership,front,back. Qed.
Theorem authored_hole p n m rs i o : p<=i -> i<p+m ->
 ~owns (project p n m rs) i o.
Proof.
 intros L H M. apply retained_iff in M. destruct M as [[_ X]|[d [E _]]].
 - exact (separate X L).
 - subst i. exact (separate H (plus_left _ _)).
Qed.
Theorem merge_exact a b i o : contiguous a b=true ->
 (maps (PageUpdate.merge a b) i o <-> maps a i o \/ maps b i o).
Proof.
 unfold contiguous,maps,PageUpdate.merge. cbn [width original live].
 intros C. apply andb_iff in C as [A B]. apply eqb_true in A,B. rewrite <-A,<-B.
 split.
 - intros [k [L [-> ->]]]. destruct (Nat.ltb k (width a)) eqn:K.
   + left. apply le_bool in K. exists k. auto.
   + right. apply less_true in K. exists (k-width a).
     rewrite <-!assoc,split_order by exact K. repeat split.
     apply (proj1 (plus_lt (width a) _ _)). now rewrite split_order by exact K.
 - intros [[k [L [-> ->]]]|[k [L [-> ->]]]].
   + exists k. repeat split. exact (trans L (plus_left _ _)).
   + exists (width a+k). rewrite !assoc. repeat split. apply plus_lt,L.
Qed.
Theorem exact_epoch node shift note :
 current node shift note=true <-> node=true /\ shift=true /\ note=true.
Proof. unfold current. rewrite !andb_iff. intuition. Qed.
Theorem unchanged_iff edited note size units present a b n orig span ann :
 intact edited note size units present a b n orig span ann=true <->
 edited=false /\ note=false /\ size=units /\
 (if Nat.eqb size 0 then present=false else
  present=true /\ a=0 /\ b=size /\ n=1 /\ orig=0 /\ span=size /\ ann=false).
Proof.
 unfold intact. split.
 - destruct edited,note;try discriminate. cbn [orb].
   destruct (Nat.eqb size units) eqn:E;[|discriminate]. apply eqb_true in E.
   destruct (Nat.eqb size 0).
   + destruct present;try discriminate. auto.
   + destruct present;[|discriminate]. destruct (Nat.eqb a 0) eqn:A;[|discriminate].
     destruct (Nat.eqb b size) eqn:B;[|discriminate]. destruct (Nat.eqb n 1) eqn:N;[|discriminate].
     cbn [negb orb]. intros H. apply andb_iff in H as [H W]. apply andb_iff in H as [O S].
     apply eqb_true in A,B,N,O,S. destruct ann;[discriminate|]. repeat split;assumption.
 - intros [-> [-> [<- K]]]. rewrite self_equal. destruct (Nat.eqb size 0).
   + now rewrite K.
   + destruct K as [-> [-> [-> [-> [-> [-> ->]]]]]]. now rewrite !self_equal.
Qed.
Print Assumptions retained_iff.
Print Assumptions merge_exact.
Print Assumptions unchanged_iff.

Lemma cut_left rs : forall a b p, ranges a b rs -> a<=p ->
 ranges a p (flat_map (leftPart p) rs).
Proof.
 induction rs as [|r t IH];intros a b p R L;[exact L|].
 destruct R as [A [W R]]. cbn [flat_map]. unfold leftPart at 1.
 destruct (Nat.leb _ _) eqn:E.
 - apply le_bool in E. split;[exact A|]. split;[exact W|exact (IH _ _ _ R E)].
 - apply opposite in E.
   assert (X:forall xs x y,ranges x y xs -> p<=x -> flat_map (leftPart p) xs=[]).
   { induction xs as [|h xs J];intros x y T K;[reflexivity|].
     destruct T as [U [V T]]. cbn [flat_map]. unfold leftPart at 1.
     pose proof (trans K U) as D. rewrite (less_false _ _ (proj1 (le_bool _ _) D)).
     destruct (Nat.leb _ _) eqn:Y.
     - apply le_bool in Y. exfalso. exact (separate (width_end _ V) (trans Y D)).
     - exact (J _ _ T (trans D (plus_left _ _))). }
   rewrite (X _ _ _ R (weak E)). destruct (Nat.ltb _ _) eqn:T;[|exact L].
   apply le_bool in T. cbn [app slice ranges nowEnd live width]. unfold nowEnd. cbn [live width]. rewrite <-plus_n_O.
   pose proof (split_order _ _ (proj1 (le_bool _ _) (weak T))) as Y. unfold slice. cbn [live width]. rewrite <-plus_n_O,Y.
   split;[exact A|]. split;[|apply le_n]. destruct (p-live r) eqn:H.
   + rewrite <-plus_n_O in Y. subst p. exfalso;exact (no_cycle T).
   + apply le_n_S,le_0_n.
Qed.
Lemma relocate_monotone start stop a b :
 a<=b -> start+(a-stop)<=start+(b-stop).
Proof.
 intro L. apply plus_both;[apply le_n|]. revert a b L.
 induction stop;intros [|a] [|b] L;cbn [Nat.sub];try exact L;try apply le_0_n;
 try solve [inversion L]. apply IHstop,le_S_n,L.
Qed.
Lemma relocation stop start r :
 0<width r -> stop<nowEnd r ->
 let k:=stop-live r in let x:=live r+k in
 let t:=kept (start+(x-stop)) (original r+k) (width r-k) in
 live t=start+(live r-stop) /\ 0<width t /\ nowEnd t=start+(nowEnd r-stop).
Proof.
 unfold nowEnd. cbn [live width]. intros W H.
 destruct (le_choice (live r) stop) as [L|L].
 - pose proof (split_order _ _ (proj1 (le_bool _ _) L)) as E.
   rewrite E,(zero_sub (le_n stop)),(zero_sub L),<-plus_n_O.
   assert (K:stop-live r<width r).
   { apply (proj1 (plus_lt (live r) _ _)). now rewrite E. }
   pose proof (split_order _ _ (proj1 (le_bool _ _) (weak K))) as Y.
   repeat split.
   + destruct (width r-(stop-live r));[|apply le_n_S,le_0_n].
     rewrite <-plus_n_O in Y. exfalso;exact (separate K (eq_ind _ (fun x=>x<=stop-live r) (le_n _) _ Y)).
   + f_equal.
     replace (live r+width r) with (stop+(width r-(stop-live r))).
     * symmetry. apply sub_plus.
     * rewrite <-E at 1. now rewrite <-assoc,Y.
 - rewrite (zero_sub L),<-plus_n_O.
   replace (width r-0) with (width r) by now destruct (width r).
   repeat split.
   + exact W.
   + rewrite <-assoc. f_equal. replace (live r+width r) with (stop+(live r-stop+width r)).
     * symmetry. apply sub_plus.
     * rewrite assoc,split_order by (apply le_bool;exact L). reflexivity.
Qed.
Lemma cut_right rs : forall a b stop start,ranges a b rs ->
 ranges (start+(a-stop)) (start+(b-stop)) (flat_map (shiftPart stop start) rs).
Proof.
 induction rs as [|r t IH];intros a b stop start R;[apply relocate_monotone,R|].
 destruct R as [A [W R]]. cbn [flat_map]. unfold shiftPart at 1.
 pose proof (IH _ _ stop start R) as T.
 destruct (Nat.leb (live r+width r) stop) eqn:B.
 - exact (relax T (relocate_monotone start stop (trans A (plus_left _ _)))).
 - apply opposite in B. destruct (@relocation stop start r W B) as [K [L M]].
   unfold slice. cbn [app live width original]. split;[cbn [live] in K;cbn [live];rewrite K;apply relocate_monotone,A|]. split;[exact L|]. rewrite M. exact T.
Qed.
Theorem updated_ranges b rs p n m : ranges 0 b rs -> p+n<=b ->
 ranges 0 (p+m+(b-(p+n))) (project p n m rs).
Proof.
 intros R L. unfold project. apply (range_join _ (@cut_left rs _ _ p R (le_0_n p))).
 pose proof (@cut_right rs _ _ (p+n) (p+m) R) as B. cbn [Nat.sub] in B. rewrite <-plus_n_O in B.
 exact (relax B (plus_left p m)).
Qed.
Print Assumptions updated_ranges.

(* Re-enter page search after any finite history of insertions and
   deletions. A packed slot may stand for an entire subtree. *)
Inductive Edits : nat -> list Run -> nat -> list Run -> Prop :=
 | initial n rs : Edits n rs n rs
 | change n rs b now p take put :
    Edits n rs b now -> p+take<=b ->
    Edits n rs (p+put+(b-(p+take))) (project p take put now).
Theorem ordered_history n rs b now :
 ranges 0 n rs -> Edits n rs b now -> ranges 0 b now.
Proof.
 intros R E. induction E;[exact R|]. apply updated_ranges;auto.
Qed.
Definition packed b rs:=[slot 0 b rs].
Theorem after_history n rs b now p :
 ranges 0 n rs -> Edits n rs b now -> 0<b ->
 nativeGap n b p (packed b now)=gapAt n b p now.
Proof.
 intros R E B. pose proof (ordered_history R E) as T.
 assert (V:valid 0 (packed b now)).
 { split;[apply le_n|]. split;[exact B|]. split;[exact T|exact I]. }
 rewrite (@tree_gap _ _ _ _ _ V). cbn [packed flatten runs].
 assert (N:now++[]=now) by (clear;induction now;cbn;congruence).
 now rewrite N.
Qed.
Print Assumptions after_history.
