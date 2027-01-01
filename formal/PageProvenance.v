(* Simultaneous ownership in both directions, including duplicate text,
   deletion seams, and the case in which a repaint changes only metadata.
   No character comparison is used to construct a previous coordinate. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Operations Rendering NativeEdit StringEditor Selection Restriction
 Rank Balance Bridge SparseReplay Damage OwnerPath PageProgram QtOwnership PageSearch PageUpdate
 PageSplice ScopeBoundaries PageRegroup.
Require Adjacent.

Definition origin n := match n with 0=>[]|S k=>[kept 0 0 (S k)] end.
Definition monotone rs := forall i o j q,
 owns rs i o ->owns rs j q -> (i<=j <->o<=q).
Lemma identity n i o:owns (origin n) i o <-> i=o /\ i<n.
Proof.
 destruct n as [|n].
 - split;[contradiction|intros [_ L];inversion L].
 - change (owns [kept 0 0 (S n)] i o <-> i=o /\ i<S n). rewrite PageSplice.single. unfold maps. cbn [live original width Nat.add]. split.
   + intros [k [B [-> ->]]]. auto.
   + intros [-> B]. exists o. auto.
Qed.
Lemma initial_ranges n:ranges 0 n (origin n).
Proof. destruct n;[constructor|]. split;[constructor|]. split;[apply le_n_S,le_0_n|constructor]. Qed.
Lemma cancel a x y:a+x<=a+y <-> x<=y.
Proof. split;[apply strip_base|apply plus_both,le_n]. Qed.
Lemma left_right i p n d:i<p -> i<=p+n+d.
Proof. intro H. exact (trans (weak H) (trans (plus_left _ _) (plus_left _ _))). Qed.
Lemma right_left i p n d:i<p -> ~p+n+d<=i.
Proof. intro H. exact (PageSplice.separate (trans H (trans (plus_left _ _) (plus_left _ _)))). Qed.
Theorem transport rs p n m:monotone rs ->monotone (project p n m rs).
Proof.
 intros H i o j q I J. apply retained_iff in I,J.
 destruct I as [[I A]|[d [-> I]]];destruct J as [[J B]|[k [-> J]]].
 - exact (H _ _ _ _ I J).
 - rewrite <-(H _ _ _ _ I J). split;intros;now apply left_right.
 - rewrite <-(H _ _ _ _ I J). split;intro D;exfalso;exact (right_left _ _ _ _ B D).
 - rewrite <-(H _ _ _ _ I J),!cancel. reflexivity.
Qed.
Theorem every_edit n m rs:Edits n (origin n) m rs ->
 monotone rs /\ ranges 0 m rs /\ forall i o,owns rs i o ->o<n.
Proof.
 intro E. split;[|split;[exact (ordered_history (initial_ranges _) E)|]].
 - remember (origin n) as init in E. induction E;[|apply transport;auto].
   subst rs. intros i o j q I J. apply identity in I,J. now destruct I as [-> _],J as [-> _].
 - remember (origin n) as init in E. induction E.
   + subst rs. intros i o I. apply identity in I as [<- H];exact H.
   + intros i o H'. apply retained_iff in H'. destruct H' as [[I _]|[d [_ I]]];eapply IHE;eauto.
Qed.
Theorem bidirectional n m rs pages i j x y :
 Edits n (origin n) m rs ->Packed (leaves rs) pages ->
 owns (flatten pages) i x -> owns (flatten pages) j y ->
 (i=j <-> x=y) /\ (i<j <-> x<y) /\ x<n /\ y<n.
Proof.
 intros E P. destruct (retained P) as [F _]. rewrite F,all_leaves.
 intros A B. destruct (every_edit _ _ _ E) as [M [_ W]].
 pose proof (M _ _ _ _ A B) as L. pose proof (M _ _ _ _ B A) as R.
 split.
 - split;intros D;apply both_way;[apply L|apply R|apply L|apply R];now rewrite D.
 - split;[|split;eapply W;eassumption]. split;intro D.
   + destruct (Adjacent.before_or_at x y) as [K|K];[assumption|]. apply R in K. exfalso. now apply (PageSplice.separate D).
   + destruct (Adjacent.before_or_at i j) as [K|K];[assumption|]. apply R in K. exfalso. now apply (PageSplice.separate D).
Qed.
Print Assumptions bidirectional.

Lemma previous_boundary pos prior pre last:
 Passed pos prior pre last ->
 forall m post,ranges (previousEnd nowEnd prior) m (pre++post) ->
 previousEnd nowEnd prior<=previousEnd nowEnd last /\
 ranges (previousEnd nowEnd last) m post /\
 (forall i x,owns pre i x -> i<previousEnd nowEnd last).
Proof.
 intro H. induction H as [p|p r more final L U Q IH];intros m post V.
 - split;[constructor|]. split;[exact V|intros i x E;contradiction].
 - destruct V as [A [W T]]. destruct (IH _ _ T) as [Z [K B]].
   split;[exact (trans A (trans (plus_left _ _) Z))|]. split;[exact K|].
   intros i x [E|E];[exact (trans (proj2 (mapped_bounds E)) Z)|exact (B _ _ E)].
Qed.
Lemma after_boundary rs a m i x:ranges a m rs ->owns rs i x ->a<=i.
Proof.
 revert a. induction rs as [|r t IH];intros a V O;[contradiction|].
 destruct V as [L [_ T]]. destruct O as [E|E].
 - exact (trans L (proj1 (mapped_bounds E))).
 - exact (trans L (trans (plus_left _ _) (IH _ T E))).
Qed.
Lemma left_witness pos pre last:
 Passed pos None pre last ->
 forall m post,ranges 0 m (pre++post) ->
 pre=[] \/ exists i x,owns pre i x /\
 S i=previousEnd nowEnd last /\ S x=previousEnd oldEnd last.
Proof.
 intros H m post V. destruct pre as [|h t];[now left|right].
 assert (K:forall xs prior a,Passed pos prior xs last ->
  ranges a m (xs++post) ->xs<>[] ->
  exists i x,owns xs i x /\ S i=previousEnd nowEnd last /\ S x=previousEnd oldEnd last).
 { induction xs as [|r xs IH];intros prior a P G N;[contradiction|].
   inversion P;subst. destruct G as [_ [W T]].
   destruct xs as [|s xs].
   - match goal with B:Passed pos _ [] last|-_=>inversion B;subst end.
     destruct (width r) as [|n] eqn:E;[inversion W|].
     exists (live r+n),(original r+n). split;[left;exists n;rewrite E;auto|].
     unfold previousEnd,nowEnd,oldEnd. now rewrite E,<-!plus_n_Sm.
   - destruct (IH (Some r) (nowEnd r) ltac:(assumption) T ltac:(discriminate))
       as [i [x [B F]]]. exists i,x. split;[right;exact B|exact F]. }
 exact (K _ None 0 H V ltac:(discriminate)).
Qed.

Lemma previous_units pos pre post last m:
 Passed pos None pre last -> ranges 0 m (pre++post) ->
 monotone (pre++post) ->
 forall i x,owns pre i x ->
 i<previousEnd nowEnd last /\ x<previousEnd oldEnd last.
Proof.
 intros P V M i x H. pose proof (proj2 (proj2 (previous_boundary _ _ _ _ P m post V)) i x H) as L.
 split;[exact L|]. destruct (left_witness _ _ _ P m post V) as [E|[j [y [R [A B]]]]].
 - subst pre. contradiction.
 - rewrite <-A in L. rewrite <-B. apply le_n_S.
   apply (proj1 (M i x j y ltac:(apply ownership;now left) ltac:(apply ownership;now left))).
   now apply le_S_n.
Qed.
Lemma next_units pre r t a m:
 ranges a m (r::t) -> monotone (pre++r::t) ->
 forall i x,owns (r::t) i x ->live r<=i /\ original r<=x.
Proof.
 intros [_ [W T]] M i x H.
 assert (A:live r<=i).
 { exact (after_boundary _ _ _ _ _ (conj (le_n _) (conj W T):ranges (live r) m (r::t)) H). }
 split;[exact A|].
 assert (O:owns (pre++r::t) (live r) (original r)).
 { apply ownership. right. left. exists 0. now rewrite <-!plus_n_O. }
 exact (proj1 (M _ _ _ _ O (proj2 (ownership pre (r::t) i x) (or_intror H))) A).
Qed.

(* Successful search excludes every retained point on BOTH axes.
   A gap in the live index is not by itself permission to overwrite a
   location of the old source that survives somewhere else. *)
Theorem protects_survivors n m rs pages p k g :
 Edits n (origin n) m rs -> Packed (leaves rs) pages ->
 treeReceipt n m pages p k=Some g ->
 nowStart g<=p /\ p+k<=nowStart g+added g /\
 oldStart g+removed g<=n /\
 forall i x,owns (flatten pages) i x ->
  (i<nowStart g /\ x<oldStart g) \/
  (nowStart g+added g<=i /\ oldStart g+removed g<=x).
Proof.
 intros E P H. destruct (every_edit _ _ _ E) as [M [A _]].
 destruct (retained P) as [F K]. rewrite all_leaves in F.
 specialize (K 0 (@leaf_valid rs 0 m A)).
 destruct (@bound_in_tree n m pages 0 p k g K H)
   as [pre [post [l [r [X [L [R [B [C [U [V [D [J T]]]]]]]]]]]]].
 split;[exact J|]. split;[exact T|]. split;[exact D|].
 rewrite X,B,U in *.
 rewrite C,V. rewrite <-F in A,M.
 intros i x W. apply ownership in W as [W|W].
 - left. exact (previous_units _ _ _ _ _ L A M _ _ W).
 - right. destruct r as [r|];[|subst post;contradiction].
   destruct R as [tail [-> _]]. destruct (previous_boundary _ _ _ _ L m (r::tail) A) as [_ [Z _]].
   exact (next_units _ _ _ _ _ Z M _ _ W).
Qed.
Print Assumptions every_edit.
Print Assumptions protects_survivors.
