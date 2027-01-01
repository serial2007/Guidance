(* Only the missing height belongs to Guidance. Qt owns the centre,
   including every inline object and each composed glyph. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Bridge Selection Damage Restriction HighlightKernel.
Require PageSplice PageProvenance Adjacent.

Lemma difference_exact a b : difference a b=a-b.
Proof.
 unfold difference. destruct (Nat.leb _ _) eqn:B;[reflexivity|].
 symmetry. exact (PageSplice.zero_sub (PageSplice.weak (PageSplice.opposite _ _ B))).
Qed.
Lemma bounded x y: minimum x y<=x /\ minimum x y<=y.
Proof.
 unfold minimum. destruct (Nat.ltb _ _) eqn:B.
 - apply le_bool in B. split;[constructor|exact (PageSplice.weak B)].
 - apply less_true,le_bool in B. split;[exact B|constructor].
Qed.
Lemma lower a x y:a<=x ->a<=y ->a<=minimum x y.
Proof. unfold minimum. now destruct (Nat.ltb _ _). Qed.
Lemma exact x y:y<=x -> minimum x y=y.
Proof.
 intro H. apply both_way;[apply bounded|now apply lower].
Qed.
Lemma smaller x y:x<=y ->minimum x y=x.
Proof. intro H. apply both_way;[apply bounded|now apply lower]. Qed.
Lemma spare a b n:n<=a+b -> n-b<=a.
Proof.
 intro L. destruct (le_choice n b) as [B|B].
 - rewrite (PageSplice.zero_sub B);apply le_0_n.
 - apply (proj1 (PageProvenance.cancel b _ _)).
   rewrite (split_order _ _ (proj1 (le_bool _ _) B)),comm. exact L.
Qed.
Lemma subtraction a b :a-b<=a.
Proof.
 destruct (le_choice a b) as [B|B].
 - rewrite (PageSplice.zero_sub B). apply le_0_n.
 - pose proof (split_order b a (proj1 (le_bool _ _) B)) as H.
   rewrite comm in H. rewrite <-H at 2. apply plus_left.
Qed.
Lemma upper_bounds a b n preferred :
 above a b n preferred<=a /\ above a b n preferred<=n.
Proof.
 unfold above. rewrite difference_exact. split;[apply bounded|].
 eapply trans;[apply (proj2 (bounded _ _))|].
 destruct (Nat.ltb _ _);[apply subtraction|apply bounded].
Qed.
Theorem total_height a b n pref:
 let up:=above a b n pref in let down:=below b n up in
 up<=a /\ down<=b /\ up+down=minimum n (a+b).
Proof.
 intros u d. destruct (upper_bounds a b n pref) as [U P]. split;[exact U|].
 split;[apply bounded|]. unfold d,below. rewrite difference_exact.
 assert (M:minimum a (n-b)<=u).
 { unfold u,above. rewrite difference_exact.
   destruct (Nat.ltb pref (n-b)) eqn:B;[constructor|].
   apply less_true,le_bool in B. apply lower;[apply bounded|].
   eapply trans;[apply (proj2 (bounded _ _))|]. apply lower;[apply subtraction|exact B]. }
 destruct (le_choice n (a+b)) as [L|L].
 - rewrite (exact a _ (spare _ _ _ L)) in M.
   rewrite (smaller _ _ L). rewrite exact;[apply split_order,le_bool,P|].
   apply spare. destruct (le_choice b n) as [B|B].
   + rewrite <- (split_order b n (proj1 (le_bool _ _) B)) at 1. apply plus_both;[constructor|exact M].
   + exact (trans B (plus_left _ _)).
 - rewrite (exact _ _ L).
   assert (A:a<=n-b).
   { apply (proj1 (PageProvenance.cancel b _ _)).
     assert (G:b<=n) by (rewrite comm in L;exact (trans (plus_left _ _) L)).
     rewrite (split_order _ _ (proj1 (le_bool _ _) G)),comm. exact L. }
   rewrite (smaller _ _ A) in M. fold u in U. rewrite (both_way U M). rewrite smaller;[reflexivity|].
   apply (proj1 (PageProvenance.cancel a _ _)).
   rewrite (split_order _ _ (proj1 (le_bool _ _) (trans (plus_left _ _) L))). exact L.
Qed.
Print Assumptions total_height.
