(* Connect Editor::publishSlice to the page update for an arbitrary
   sequence of successful, bounded commands. A newly written unit cannot
   be reclassified as old simply because its spelling happens to match. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Operations Rendering Reload Native NativeEdit StringEditor Selection Restriction
 Rank Balance Bridge SparseReplay Damage OwnerPath PageProgram QtOwnership PageSearch PageUpdate
 PageSplice ScopeBoundaries PageRegroup PageProvenance CommandProgram.
Require SemanticInput Commands MergedRanges.

Definition faithful original current rs :=
 forall i x,owns rs i x ->get current i=get original x.
Lemma suffix a b tail n:get (a++b++tail) (length a+length b+n)=get tail n.
Proof. rewrite <-length_app,app_assoc. apply SemanticInput.get_after. Qed.
Lemma paste old a b c replacement rs:
 faithful old (a++b++c) rs ->
 faithful old (a++replacement++c) (project (length a) (length b) (length replacement) rs).
Proof.
 intros H i x N. apply retained_iff in N. destruct N as [[P L]|[d [-> P]]].
 - rewrite (SemanticInput.earlier_unit _ _ L). rewrite <- (H _ _ P).
   symmetry. now apply SemanticInput.earlier_unit.
 - rewrite suffix,<- (H _ _ P),suffix. reflexivity.
Qed.
Theorem published cap raw p z value out :
 publishSlice cap raw (Offset p) (Offset z) value=Some out ->
 exists a b c,raw=a++b++c /\ out=a++value++c /\ length a=p /\ length b=z-p /\
  p<=z /\ z<=length raw /\ seam raw p=true /\ seam raw z=true.
Proof.
 rewrite Commands.arbitrary_slice. unfold Commands.expected.
 destruct (andb _ _) eqn:H;[|discriminate]. intro R. injection R as <-.
 apply andb_iff in H as [G S]. apply andb_iff in G as [P Z]. apply andb_iff in S as [_ [L T]%andb_iff].
 apply le_bool in P,Z.
 exists (firstn p raw),(firstn (z-p) (skipn p raw)), (skipn z raw).
 split.
 - pose proof (take_drop (skipn p raw) (z-p)) as F.
   rewrite <-MergedRanges.skip_sum,(split_order _ _ (proj1 (le_bool _ _) P)) in F.
   now rewrite F,take_drop.
 - split;[reflexivity|]. split.
   + apply keep_length,le_bool. exact (trans P Z).
   + split;[|auto]. apply keep_length. rewrite consumed by (apply le_bool;exact (trans P Z)).
     apply sub_le,le_bool,Z.
Qed.

Inductive Written (base:Text):Text->list Run->Prop:=
 | fresh:Written base base (origin (length base))
 | submit raw rs limit p z value out:
   Written base raw rs ->
   publishSlice limit raw (Offset p) (Offset z) value=Some out ->
   Written base out (project p (z-p) (length value) rs).
Theorem history base current rs:Written base current rs ->
 Edits (length base) (origin (length base)) (length current) rs /\
 faithful base current rs.
Proof.
 intro W. induction W as [|raw rs limit p z value out _ [R F] H].
 - split;[constructor|]. intros i x M. apply identity in M as [-> _]. reflexivity.
 - destruct (published _ _ _ _ _ _ H) as [a [b [c [A [B [P [K [L [U _]]]]]]]]].
   split.
   + pose proof (@PageSplice.change _ _ _ _ p (z-p) (length value) R
       ltac:(rewrite (split_order _ _ (proj1 (le_bool _ _) L));assumption)) as Q.
     rewrite <-K,<-P,A,!length_app,!assoc,sub_plus in Q. rewrite B,<-K,<-P,!length_app,!assoc. exact Q.
   + rewrite A in F. rewrite B,<-K,<-P. now apply paste.
Qed.

Theorem preserved_and_disjoint base current rs pages p k g :
 Written base current rs -> Packed (leaves rs) pages ->
 treeReceipt (length base) (length current) pages p k=Some g ->
 (forall i x,owns (flatten pages) i x ->
    get current i=get base x /\ x<length base /\
    ((i<nowStart g /\ x<oldStart g) \/
     (nowStart g+added g<=i /\ oldStart g+removed g<=x))) /\
 (forall i j x y,owns (flatten pages) i x ->owns (flatten pages) j y ->
     (i=j <-> x=y) /\ (i<j <-> x<y)).
Proof.
 intros W P G. destruct (history _ _ _ W) as [E F].
 destruct (protects_survivors _ _ _ _ _ _ _ E P G) as [_ [_ [_ D]]].
 split.
 - intros i x A. specialize (D _ _ A). destruct (retained P) as [K _].
   rewrite K,all_leaves in A. split;[now apply F|]. split;[|exact D].
   exact (proj2 (proj2 (every_edit _ _ _ E)) _ _ A).
 - intros i j x y A B. destruct (bidirectional _ _ _ _ _ _ _ _ E P A B) as [I [J _]]. auto.
Qed.
Print Assumptions history.
Print Assumptions preserved_and_disjoint.

Require SeamReparse.
Definition RetainedAfter base out next :=
 Written base out next /\ faithful base out next /\
 (forall read,SeamReparse.Reparsed read out) /\
 (forall pages p k g,Packed (leaves next) pages ->
  treeReceipt (length base) (length out) pages p k=Some g ->
  (forall i x,owns (flatten pages) i x ->
     get out i=get base x /\ x<length base /\
     ((i<nowStart g /\ x<oldStart g) \/
      (nowStart g+added g<=i /\ oldStart g+removed g<=x))) /\
  (forall i j x y,owns (flatten pages) i x ->owns (flatten pages) j y ->
     (i=j <-> x=y) /\ (i<j <-> x<y))).
Theorem next_version base raw rs p z limit value out :
 Written base raw rs ->
 publishSlice limit raw (Offset p) (Offset z) value=Some out ->
 let next:=project p (z-p) (length value) rs in
 RetainedAfter base out next /\
 (forall i x,p<=i ->i<p+length value -> ~owns next i x) /\
 (forall i x,owns next i x <->
   (owns rs i x /\ i<p) \/ (exists d,i=p+length value+d /\ owns rs (z+d) x)).
Proof.
 intros W H next.
 pose proof (submit _ _ _ _ _ _ _ _ W H) as G.
 destruct (published _ _ _ _ _ _ H) as [a [b [c [_ [_ [_ [_ [B _]]]]]]]].
 split.
 - split;[exact G|]. split;[exact (proj2 (history _ _ _ G))|].
   split;[intro read;exact (SeamReparse.rebuilt read out)|].
   intros pages p0 k g P R. exact (preserved_and_disjoint _ _ _ _ _ _ _ G P R).
 - split;[intros i x;apply authored_hole|]. intros i x. unfold next.
   rewrite retained_iff,(split_order _ _ (proj1 (le_bool _ _) B)). reflexivity.
Qed.
Print Assumptions next_version.
