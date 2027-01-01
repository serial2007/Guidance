(* The native text engine adds the layout-local position to the block
   start. It does so before dispatch, even when the item now lies at a
   coordinate past that block in the uncomposed document. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering NativeEdit StringEditor Rank Balance
 Bridge Selection Restriction Damage PreeditPosition.
Require Adjacent PageSplice PageProvenance.

Lemma before a n i:i<a ->logical (Some (a,n)) i=Some i.
Proof. intro L. unfold logical,Nat.ltb. now rewrite (proj1 (le_bool _ _) L). Qed.
Lemma inside a n d:d<n ->logical (Some (a,n)) (a+d)=None.
Proof.
 intro L. unfold logical. rewrite not_beyond_start,sub_plus.
 unfold Nat.ltb. now rewrite (proj1 (le_bool _ _) L).
Qed.
Lemma later a n i:a<=i ->logical (Some (a,n)) (i+n)=Some i.
Proof.
 intro L. unfold logical.
 rewrite (less_false _ _ (proj1 (le_bool _ _) (trans L (plus_left i n)))).
 assert (K:n<=i+n-a).
 { apply (proj1 (PageProvenance.cancel a _ _)).
   rewrite (split_order _ _ (proj1 (le_bool _ _) (trans L (plus_left i n)))).
   exact (plus_both L (le_n _)). }
 rewrite (less_false _ _ (proj1 (le_bool _ _) K)),comm,sub_plus. reflexivity.
Qed.
Theorem original_unit pre i :logical pre (visible pre i true)=Some i.
Proof.
 destruct pre as [[a n]|];[|reflexivity]. cbn [visible].
 destruct (Adjacent.before_or_at a i) as [L|L].
 - unfold Nat.ltb. rewrite (proj1 (le_bool _ _) L). apply later,PageSplice.weak,L.
 - rewrite (less_false _ _ (proj1 (le_bool _ _) L)).
   destruct (Nat.eqb i a) eqn:E.
   + apply eqb_true in E. subst i. apply later,le_n.
   + apply before. destruct (Adjacent.before_or_at i a) as [B|B];[assumption|].
     rewrite (both_way L B),self_equal in E. discriminate.
Qed.
Theorem measured lookup b size pre i :
 lookup b=Some (block b size pre) ->i<size ->
 let column:=visible pre i true in
 original lookup (b+column) column=Some (b+i).
Proof.
 intros H L c. unfold original.
 assert (C:c<=b+c) by (rewrite comm;apply plus_left).
 rewrite (proj1 (le_bool _ _) C),comm,sub_plus,H. cbn [start composition].
 unfold c. rewrite self_equal,original_unit. cbn [PreeditPosition.size]. unfold Nat.ltb. now rewrite (proj1 (le_bool _ _) L).
Qed.
Theorem no_temporary_owner lookup b size a n d :
 lookup b=Some (block b size (Some (a,n))) -> d<n ->
 original lookup (b+(a+d)) (a+d)=None.
Proof.
 intros H D. unfold original. rewrite (comm b (a+d)),le_plus,sub_plus,H. cbn [start composition].
 now rewrite self_equal,inside.
Qed.
Theorem independent_of_growth old fresh b size i a n m :
 old b=Some (block b size (Some (a,n))) ->
 fresh b=Some (block b size (Some (a,m))) -> i<size ->
 let p:=visible (Some (a,n)) i true in let q:=visible (Some (a,m)) i true in
 original old (b+p) p=original fresh (b+q) q.
Proof.
 intros L R I p q. exact (eq_trans (measured _ _ _ _ _ L I) (eq_sym (measured _ _ _ _ _ R I))).
Qed.
Print Assumptions measured.
Print Assumptions no_temporary_owner.
Print Assumptions independent_of_growth.
