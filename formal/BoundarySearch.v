(* Both legacy index lookups are partitions: an owner search counts
   earlier positions, and a change search counts starts at or before p.
   Ties are deliberate. A deletion and insertion can share a seam. *)
Require Import EditRender Kernel Rendering Operations StringEditor Selection
  Restriction Rank FenceLookup NativeRank Balance Bridge BuildTree.
Set Implicit Arguments.

Require Import Metadata.
Definition cutAt f lo hi desired :=
  lo<=desired /\ desired<=hi /\
    forall i, lo<=i -> i<hi -> f i=Nat.ltb i desired.
Lemma midpoint lo hi :
  lo<hi -> lo+Nat.div2 (hi-lo)<hi.
Proof.
  intro H. pose proof (le_S_n _ _ (le_S _ _ H)) as K.
  pose proof (split_order _ _ (proj1 (le_bool _ _) K)) as E.
  destruct (hi-lo) as [|d] eqn:D.
  - rewrite <-plus_n_O in E. rewrite E in H. exfalso. exact (no_cycle H).
  - unfold lt. rewrite plus_n_Sm. pose proof (proj1 (parts d)) as U.
    exact (trans (plus_both (le_n lo) (le_n_S _ _ U)) (eq_ind _ (fun x=>lo+S d<=x) (le_n _) _ E)).
Qed.
Theorem partition_cut f fuel : forall lo hi k,
  cutAt f lo hi k -> hi-lo<fuel -> partition f fuel lo hi=Some k.
Proof.
  induction fuel as [|fuel IH];intros lo hi k [L [H F]] B;[inversion B|].
  cbn [partition]. destruct (Nat.ltb lo hi) eqn:D.
  - apply le_bool in D. pose proof (midpoint D) as R.
    set (mid:=lo+Nat.div2 (hi-lo)) in *. pose proof (plus_left lo (Nat.div2 (hi-lo))) as A. fold mid in A.
    rewrite (F _ A R). apply le_S_n in B.
    destruct (Nat.ltb mid k) eqn:Y.
    + apply le_bool in Y. apply IH.
      * split;[exact Y|]. split;[exact H|]. intros i X Z.
        exact (F i (trans A (trans (le_S _ _ (le_n _)) X)) Z).
      * eapply trans;[|exact B].
        apply le_bool.
        assert (T:Nat.leb (lo+S (hi-S mid)) hi=true).
        { rewrite <-plus_n_Sm. eapply leb_chain.
          - exact (add_right (S lo) (S mid) (hi-S mid) (proj1 (le_bool _ _) (le_n_S _ _ A))).
          - rewrite (split_order _ _ (proj1 (le_bool _ _) R)). apply leb_refl. }
        exact (suffix_fits _ _ _ T).
    + apply less_true,le_bool in Y. apply IH.
      * split;[exact L|]. split;[exact Y|]. intros i X Z.
        exact (F i X (trans Z (le_S_n _ _ (le_S _ _ R)))).
      * eapply trans;[|exact B]. apply le_bool. apply suffix_fits.
        rewrite <-plus_n_Sm,(split_order _ _ (proj1 (le_bool _ _) A)). now apply le_bool.
  - apply less_true,le_bool in D. now rewrite (both_way L (trans H D)).
Qed.
Print Assumptions partition_cut.
