(* Relate the per-owner RangeBuilder instances to the one used for the
   recorded draft. In particular no identical-looking slot can consume
   an edit assigned to a later owner. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Native NativeEdit Operations Rendering StringEditor
 Selection Restriction Rank Balance Damage Reload Origins OwnerPath OwnerReplay
 EditedProgram EditedBlocks ReceiptProgram ReceiptSelection ReceiptPublication
 ReceiptProgress SparseReplay.
Require ScriptFace ScopeBoundaries FrozenPairing BoundPublication.

Lemma read_refines a z s ds : forall x value pending,
 readBatch a z x s ds=Some (value,pending) ->
 merge a z x s ds=Some (value,pending).
Proof.
 induction ds as [|[[p n] v] t IH];intros x w left;[now intros|].
 cbn [readBatch merge]. destruct (orb _ _);[now intros|].
 destruct (andb (permits _ _ _ _) _);[|discriminate]. cbn [andb].
 destruct (localEdges _ _ _ _ _);[|discriminate].
 destruct (readBatch _ _ _ _ _) as [[tail rest]|] eqn:B;[|discriminate].
 now rewrite (IH _ _ _ B).
Qed.

Lemma joint s x y z :
 x<=y -> y<=z ->
 selected s x (y-x)++selected s y (z-y)=selected s x (z-x).
Proof.
 intros A B. pose proof (ScriptFace.concatenate_slices s x (y-x) (z-y)) as K.
 rewrite (count_gap A) in K. rewrite K.
 replace (z-x) with (y-x+(z-y));[reflexivity|].
 rewrite <- (sub_plus x (y-x+(z-y))),assoc,(count_gap A),(count_gap B). reflexivity.
Qed.

Lemma extend s x y ds w :
 x<=y -> y<=length s ->
 Assembly 0 (length s) s y ds [] w ->
 Assembly 0 (length s) s x ds [] (selected s x (y-x)++w).
Proof.
 intros A B H. inversion H;subst.
 - rewrite joint by assumption. constructor. exact I.
 - rewrite app_assoc,joint by assumption. apply Write;auto. eapply trans;eassumption.
Qed.

Lemma concatenate s a z x applied pending w :
 Assembly a z s x applied pending w ->
 forall rest, x<=z -> z<=length s ->
 Assembly 0 (length s) s z pending [] rest ->
 Assembly 0 (length s) s x (applied++pending) [] (w++rest).
Proof.
 intro H. induction H as [x pending Stop|x p n v edits pending tail A B C T IH];
   intros rest X Z R.
 - now apply extend.
 - rewrite <-!app_assoc. apply Write;[apply le_0_n|exact B|exact (trans C Z)|auto].
Qed.

(* Look up by a strictly increasing original offset, independent of the
   length of any prior export. This is equivalent to the vector index. *)
Fixpoint lookup (vs:list (nat*Text)) a :=
 match vs with
 | []=>[]
 | (x,w)::t=>if Nat.eqb x a then w else lookup t a
 end.
Definition proposalAt vs (b:Owner):=lookup vs (fst (extent b)).
Definition keys (bs:list Owner):=map (fun b=>fst (extent b)) bs.
Definition withKeys (bs:list Owner) (f:Export):=map (fun b=>(fst (extent b),f b)) bs.
Lemma snapshot_keys old bs ds vs :
 recordedValues old bs ds=Some vs -> map (@fst nat Text) vs=keys bs.
Proof.
 revert ds vs. induction bs as [|b bs IH];intros ds vs.
 - destruct ds;[|discriminate]. intro H. now injection H as <-.
 - cbn [recordedValues]. destruct (extent b) as [a z] eqn:E.
   destruct (orb _ _);[discriminate|]. destruct (readBatch _ _ _ _ _) as [[w rest]|];[|discriminate].
   destruct (Nat.eqb _ _);[discriminate|]. destruct (recordedValues _ _ _) as [t|] eqn:R;[|discriminate].
   intro H. injection H as <-. cbn [keys map]. now rewrite E,(IH _ _ R).
Qed.
Lemma later_key n emit bs : forall x,
 chain n x (outputs emit bs) ->
 forall b,member b bs -> x<=fst (extent b).
Proof.
 induction bs as [|h t IH];intros x C b M;[contradiction|].
 destruct C as [A [B [_ T]]]. destruct M as [->|M];[exact A|].
 exact (trans A (trans (trans (le_S _ _ (le_n _)) B) (IH _ T b M))).
Qed.
Lemma slot_exact n emit bs : forall x vs,
 chain n x (outputs emit bs) -> map (@fst nat Text) vs=keys bs ->
 withKeys bs (proposalAt vs)=vs.
Proof.
 induction bs as [|b bs IH];intros x [|[a s] t] C K;try discriminate;try reflexivity.
 cbn [map keys fst] in K. injection K as A E. subst a.
 destruct C as [L [M [_ R]]].
 cbn [withKeys map proposalAt lookup]. rewrite self_equal. f_equal.
 transitivity (withKeys bs (proposalAt t));[|exact (IH _ t R E)].
 assert (H:forall u,member u bs -> Nat.eqb (fst (extent b)) (fst (extent u))=false).
 { intros u U. pose proof (later_key _ _ _ _ R _ U) as T.
   destruct (Nat.eqb _ _) eqn:D;[|reflexivity]. apply eqb_true in D.
   rewrite <-D in T. exfalso. exact (Bridge.no_cycle (trans M T)). }
 clear -H. induction bs as [|u bs IH];[reflexivity|].
 cbn [map withKeys]. rewrite (H u (or_introl eq_refl)).
 f_equal. apply IH. intros v V. apply H. now right.
Qed.

Theorem complete_batch old emit bs : forall x ds,
 chain (length old) x (outputs emit bs) ->
 recordedValues old bs ds=Some (withKeys bs emit) ->
 Assembly 0 (length old) old x ds [] (after (interpretation old x (outputs emit bs))).
Proof.
 induction bs as [|b t IH];intros x ds C H.
 - destruct ds;[|discriminate]. cbn [outputs map interpretation after].
   cbn [chain] in C.
   replace (skipn x old) with (selected old x (length old-x)).
   + constructor. exact I.
   + unfold selected. rewrite <-(consumed _ _ (proj1 (le_bool _ _) C)). apply FrozenPairing.whole.
 - cbn [outputs map chain] in C. destruct C as [A [Z [L T]]].
   cbn [recordedValues withKeys map] in H.
   destruct (extent b) as [a z] eqn:E. cbn [fst snd] in A,Z,L,T,H.
   destruct (orb _ _) in H;[discriminate|].
   destruct (readBatch _ _ _ _ _) as [[w pending]|] eqn:Q;[|discriminate].
   destruct (Nat.eqb _ _) in H;[discriminate|].
   destruct (recordedValues _ _ _) as [vs|] eqn:F;[|discriminate].
   injection H as W V. subst w vs.
   destruct (@all_edits _ _ _ _ _ _ _ (read_refines _ _ _ _ _ _ _ Q)) as [patches [D G]].
   subst ds. cbn [outputs map interpretation after]. rewrite E. cbn [fst snd].
   assert (B:a<=z) by exact (trans (le_S _ _ (le_n _)) Z).
   apply extend;[exact A|exact (trans B L)|].
   exact (concatenate _ _ _ _ _ _ _ G _ B L (IH z pending T F)).
Qed.

Theorem recombine v old ds bs vs :
 makePlan v (length old) true false=Some bs ->
 recordedValues old bs ds=Some vs ->
 let emit:=proposalAt vs in
 let dest:=after (interpretation old 0 (outputs emit bs)) in
 withKeys bs emit=vs /\
 Assembly 0 (length old) old 0 ds [] dest /\
 merge 0 (length old) 0 old ds=Some (dest,[]).
Proof.
 intros P H emit dest.
 pose proof (proj1 (BoundPublication.ordered _ _ _ emit P)) as C.
 pose proof (slot_exact _ _ _ _ vs C (snapshot_keys _ _ _ _ H)) as V.
 split;[exact V|]. rewrite <-V in H.
 pose proof (complete_batch old emit bs 0 ds C H) as F.
 split;[exact F|]. pose proof (assembly_exact F) as M.
 now rewrite ScopeBoundaries.append_nil in M.
Qed.
Print Assumptions recombine.

Require Import SourceCallProgram.
Definition frozenFields (ds:list Patch) : list FrozenChange :=
 map (fun t=>let '(p,n,v):=t in (Some p,Some n,v)) ds.
Lemma actual_whole old ds : forall cursor prefix value dest,
 cursor<=length old ->
 merge 0 (length old) cursor old ds=Some (value,[]) ->
 spellChanges old (frozenFields ds) (Some (cursor,prefix))=Some dest ->
 dest=prefix++value.
Proof.
 induction ds as [|[[p n] v] ds IH];intros cursor prefix value dest L M.
 - cbn [merge] in M. injection M as <-.
   cbn [frozenFields map spellChanges nativeCommit]. intro H. injection H as <-.
   unfold selected. rewrite <- (consumed old cursor);[now rewrite FrozenPairing.whole|].
   now apply le_bool.
 - cbn [merge] in M. destruct (orb _ _) in M;[discriminate|].
   destruct (andb _ _) in M;[|discriminate].
   destruct (merge _ _ _ _ _) as [[tail pending]|] eqn:K;[|discriminate].
   injection M as <- E. subst pending.
   cbn [frozenFields map spellChanges]. unfold nativeReplace at 1.
   destruct (permits _ _ _ _) eqn:P,(seam old p),(seam old (p+n));try discriminate.
   cbn [negb]. intro H. apply grant_inside in P as [_ [X N]].
   assert (A:p+n<=length old) by (apply le_bool;now apply add_within).
   rewrite (IH _ _ _ _ A K H). unfold selected. now rewrite <-!app_assoc.
Qed.
Theorem recorded_exact v old ds bs vs announced dest :
 makePlan v (length old) true false=Some bs ->
 recordedValues old bs ds=Some vs ->
 spellFrozen old announced (frozenFields ds)=Some dest ->
 dest=after (interpretation old 0 (outputs (proposalAt vs) bs)) /\
 announced=Some (length dest).
Proof.
 intros P F. destruct (recombine _ _ _ _ _ P F) as [_ [_ M]].
 unfold spellFrozen. destruct (spellChanges _ _ _) as [t|] eqn:S,announced as [n|];try discriminate.
 destruct (Nat.eqb _ _) eqn:E;[|discriminate].
 intro H. injection H as <-. apply eqb_true in E.
 split;[exact (actual_whole _ _ _ _ _ _ (le_0_n _) M S)|now rewrite E].
Qed.
Print Assumptions recorded_exact.
