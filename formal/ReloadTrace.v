(* Position invariants for a sparse reload. A point is measured in
   the whole document, even if its anchor lies in a different hunk. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor Native NativeEdit Rank Balance
 Bridge Selection Damage Restriction Reload IndexedRows Pieces ReloadProgram ReloadView.
Require ReloadKernel Outside SparseReplay SwitchMapping.

Lemma prefix old new ds base p f:p<base -> relocate old new ds base p f=p.
Proof.
 intro P. unfold relocate,ReloadKernel.beforeCursor,Nat.ltb. now rewrite (proj1 (le_bool _ _) P).
Qed.
Lemma follows old new ds base p f:base<=p -> base<=relocate old new ds base p f.
Proof.
 intro P. unfold relocate,ReloadKernel.beforeCursor. rewrite (less_false _ _ (proj1 (le_bool _ _) P)).
 destruct (Nat.ltb _ _);[eapply trans;apply plus_left|apply plus_left].
Qed.
Lemma beyond old new ds base p f:base+length old<p ->
 relocate old new ds base p f=base+length new+(p-(base+length old)).
Proof.
 intro P. assert (L:base<=p) by (eapply trans;[apply plus_left|exact (trans (le_S _ _ (le_n _)) P)]).
 pose proof (split_order _ _ (proj1 (le_bool _ _) L)) as K.
 assert (H:length old<p-base) by (apply (@Outside.plus_cancel base);now rewrite K).
 unfold relocate,ReloadKernel.beforeCursor. rewrite (less_false _ _ (proj1 (le_bool _ _) L)).
 unfold Nat.ltb. rewrite (proj1 (le_bool _ _) H).
 replace (p-(base+length old)) with (p-base-length old);[reflexivity|].
 clear. revert p. induction base;intros [|p];try reflexivity;apply IHbase.
Qed.
Lemma window old new ds base p f:p<=base+length old ->
 relocate old new ds base p f<=base+length new.
Proof.
 intro B. destruct (Nat.ltb p base) eqn:P.
 - rewrite prefix by (apply le_bool,P). exact (trans (SwitchMapping.not_after _ _ P) (plus_left _ _)).
 - apply less_true in P. pose proof (split_order _ _ P) as E.
   assert (F:p-base<=length old) by (apply (@SparseReplay.strip_base base);now rewrite E).
   destruct (in_view old new ds base (p-base) f F) as [q [L [U _]]].
   rewrite E in L. rewrite L. apply plus_both;[constructor|exact U].
Qed.
Theorem entire_order old new ds base p q f g :
 p<q -> relocate old new ds base p f<=relocate old new ds base q g.
Proof.
 intro P. pose proof (trans (le_S _ _ (le_n _)) P) as U.
 destruct (Nat.ltb p base) eqn:L.
 - rewrite prefix by (apply le_bool,L). destruct (Nat.ltb q base) eqn:R.
   + rewrite prefix by (apply le_bool,R). exact U.
   + apply less_true,le_bool in R. exact (trans (SwitchMapping.not_after _ _ L) (follows _ _ _ _ _ _ R)).
 - apply less_true in L. destruct (Nat.ltb (base+length old) q) eqn:Q.
   + rewrite (beyond old new ds base q g (proj2 (le_bool _ _) Q)).
     destruct (Nat.ltb (base+length old) p) eqn:B.
     * rewrite beyond by (apply le_bool,B). apply plus_both;[constructor|apply SwitchMapping.monotone_minus,U].
     * apply less_true,le_bool in B. exact (trans (window _ _ _ _ _ _ B) (plus_left _ _)).
   + apply less_true,le_bool in Q. pose proof (split_order _ _ L) as A.
     pose proof (split_order _ _ (leb_chain _ _ _ L (proj1 (le_bool _ _) U))) as B.
     assert (C:p-base<q-base) by (apply (@Outside.plus_cancel base);now rewrite A,B).
     assert (D:q-base<=length old) by (apply (@SparseReplay.strip_base base);now rewrite B).
     pose proof (increasing old new ds base _ _ f g C D) as K. now rewrite A,B in K.
Qed.
Theorem bounded old new ds base tail p f :
 p<=base+length old+tail -> relocate old new ds base p f<=base+length new+tail.
Proof.
 intro B. destruct (Nat.ltb (base+length old) p) eqn:L.
 - rewrite beyond by (apply le_bool,L). apply plus_both;[constructor|].
   apply (@SparseReplay.strip_base (base+length old)).
   rewrite split_order;[exact B|apply le_bool,SwitchMapping.not_after,L].
 - apply less_true,le_bool in L. exact (trans (window _ _ _ _ _ _ L) (plus_left _ _)).
Qed.
Record State:=view {anchor:nat; focus:nat; edge:nat; size:nat}.
Definition well s:=anchor s<=size s /\ focus s<=size s /\ edge s<=size s.
Definition ordered s t:=
 (anchor s<=focus s -> anchor t<=focus t) /\
 (focus s<=anchor s -> focus t<=anchor t).
Definition update old new ds base tail a p e:=
 let '(i,j,k):=move old new ds base a p e in view i j k (base+length new+tail).
Theorem one_update old new ds base tail a p e :
 let s:=view a p e (base+length old+tail) in
 let t:=update old new ds base tail a p e in
 well s -> well t /\ ordered s t.
Proof.
 intros s t H. unfold s,t,update,well,ordered,move in *. destruct (sameText old new) as [->|].
 - tauto.
 - cbn [anchor focus size edge] in *. destruct H as [A [P E]].
   split;[repeat split;apply bounded;assumption|].
   split;intro L;inversion L;subst;try apply le_n;apply entire_order,le_n_S;assumption.
Qed.
Inductive history:State->State->Prop:=
 | unchanged s:history s s
 | hunk a p e old new ds base tail last :
    history (update old new ds base tail a p e) last ->
    history (view a p e (base+length old+tail)) last.
Theorem any_reload s t : history s t -> well s -> well t /\ ordered s t.
Proof.
 intro R. induction R;intro H;[unfold ordered;auto|].
 destruct (one_update old new ds base tail a p e H) as [A B].
 destruct (IHR A) as [D E]. split;[exact D|]. unfold ordered in *. tauto.
Qed.
Theorem append_at_end n k f :
 point [Some (n,n,0,k)] n n f 0 0=n.
Proof.
 cbn [point]. unfold ReloadKernel.left. rewrite self_equal,never_self.
 destruct f,n;reflexivity.
Qed.
Print Assumptions entire_order.
Print Assumptions any_reload.
Print Assumptions append_at_end.
