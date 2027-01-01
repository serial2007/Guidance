(* Repack any contiguous children at any height. Opening the two spines
   of a join, splitting a page, or collapsing a singleton root must leave
   both neighbour queries unchanged. Empty original projections matter. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering NativeEdit StringEditor Selection Restriction
  Rank Balance Bridge SparseReplay Damage OwnerPath PageProgram QtOwnership PageSearch PageUpdate
  PageSplice ScopeBoundaries.
Set Implicit Arguments.

Lemma grouped xs ys:flatten (xs++ys)=flatten xs++flatten ys.
Proof. induction xs;[reflexivity|]. cbn [app flatten]. now rewrite IHxs,app_assoc. Qed.
Lemma ending_valid xs:forall a,valid a xs -> a<=ending xs a.
Proof. intros a V. exact (endpoint (as_page xs V)). Qed.
Lemma separate xs ys:forall a,valid a (xs++ys) ->
 valid a xs /\ valid (ending xs a) ys.
Proof.
 induction xs as [|x xs IH];intros a V;[split;[exact I|exact V]|].
 destruct V as [L [R [G V]]]. destruct (IH _ V) as [A B]. cbn [valid ending]. tauto.
Qed.
Lemma parent h xs ys a:
 valid a (h::xs++ys) -> valid a (page (h::xs)::ys).
Proof.
 intro V. destruct (@separate (h::xs) ys a V) as [C D].
 pose proof (@summarize h xs a C) as U. destruct C as [A [B [_ E]]].
 split;[exact A|]. split;[exact (trans B (@ending_valid xs _ E))|]. split;assumption.
Qed.
Inductive Packed:list Slot->list Slot->Prop:=
 | stay initial:Packed initial initial
 | combine l h t r:Packed (l++h::t++r) (l++page (h::t)::r)
 | series a b c:Packed a b -> Packed b c -> Packed a c.
Lemma repack pre h t post:forall a,valid a (pre++h::t++post) -> valid a (pre++page (h::t)::post).
Proof.
 induction pre as [|x pre IH];intros a V;[apply parent,V|].
 destruct V as [L [R [G W]]]. split;[exact L|]. split;[exact R|]. split;[exact G|apply IH,W].
Qed.
Theorem retained xs ys:Packed xs ys -> flatten ys=flatten xs /\
 forall a,valid a xs -> valid a ys.
Proof.
 intro P. induction P;[auto| |].
 - split;[|apply repack]. rewrite !grouped. cbn [flatten page runs]. now rewrite grouped,<-!app_assoc.
 - destruct IHP1 as [A B]. destruct IHP2 as [C D]. split;[congruence|auto].
Qed.

Definition leaves rs:=map (fun r=>terminal r true) rs.
Lemma all_leaves rs:flatten (leaves rs)=rs.
Proof. unfold leaves. induction rs;[reflexivity|]. cbn [map flatten terminal runs app]. now rewrite IHrs. Qed.
Lemma leaf_valid rs:forall a b,ranges a b rs -> valid a (leaves rs).
Proof.
 unfold leaves. induction rs as [|r rs IH];intros a b R;[exact I|].
 destruct R as [A [W T]]. split;[exact A|]. split;[exact (width_end r W)|]. split.
 - split;[apply le_n|]. split;[exact W|apply le_n].
 - exact (IH _ _ T).
Qed.
Theorem all_layouts n m initial rs xs ys p k:
 ranges 0 n initial -> Edits n initial m rs ->
 Packed (leaves rs) xs -> Packed (leaves rs) ys ->
 let pair:=fun slots=>(descend true p slots,descend false p slots) in
 pair xs=neighbours p rs None /\ pair xs=pair ys /\
 nativeGap n m p xs=gapAt n m p rs /\
 nativeGap n m p xs=nativeGap n m p ys /\
 treeReceipt n m xs p k=treeReceipt n m ys p k.
Proof.
 intros R E X Y pair. pose proof (@leaf_valid rs 0 m (ordered_history R E)) as L.
 destruct (retained X) as [F A]. destruct (retained Y) as [G B].
 specialize (A _ L). specialize (B _ L). rewrite all_leaves in F,G.
 unfold pair,treeReceipt. rewrite (@tree_neighbours xs _ p A),(@tree_neighbours ys _ p B),
   (@tree_gap xs _ n m p A),(@tree_gap ys _ n m p B),F,G. repeat split.
Qed.

(* Pages with no retained units may be present at either side, including
   authored insertions and entire subtrees of newly written pieces. *)
Theorem sparse_layout n m p k a xs ys :
 valid a xs -> Packed xs ys ->
 nativeGap n m p ys=nativeGap n m p xs /\
 treeReceipt n m ys p k=treeReceipt n m xs p k.
Proof.
 intros A P. destruct (retained P) as [F B]. specialize (B _ A).
 unfold treeReceipt. rewrite (@tree_gap ys a n m p B),(@tree_gap xs a n m p A),F. split;reflexivity.
Qed.
Print Assumptions all_layouts.
Print Assumptions sparse_layout.
