(* The authority covers an old interval. Its applied receipt is the
   possibly much smaller changed middle, in two coordinate systems.
   Construct a plan for those exact receipts without assigning removed
   ownership to any prefix or suffix retained by the storage writer. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering Native NativeEdit StringEditor
 Rank Balance Selection Restriction Damage Reload Pieces Lifetime WriteState Kernel WriteExec
 MiddleProgram Middle GapProgram GapProgress SparseReplay.
Require ScopeBoundaries StageLineage.

Definition carry prefix t :=
 match t with
 | Tail s=>Tail (prefix++s)
 | Change k d v r=>Change (prefix++k) d v r end.
Lemma carry_pair prefix t :
 before (carry prefix t)=prefix++before t /\ after (carry prefix t)=prefix++after t.
Proof. destruct t;cbn [carry before after];split;try reflexivity;now rewrite <-app_assoc. Qed.
Lemma carry_index prefix t x y :
 instructions x y (carry prefix t)=instructions (x+length prefix) (y+length prefix) t.
Proof.
 destruct t;[reflexivity|]. cbn [carry instructions].
 now rewrite length_app,!assoc.
Qed.

Lemma attach x y notes k old wire piece t :
 let actual:=snd (trim piece notes (y+length k) (x+length k) old wire) in
 exists p,before p=k++old++before t /\ after p=k++wire++after t /\
 notes++instructions x y p=actual++
    instructions (x+length k+length old) (y+length k+length wire) t.
Proof.
 pose proof (splits old wire) as G. destruct (spell old wire) as [[[l d] v] r].
 destruct G as [L [R M]]. unfold trim. rewrite M,L,R.
 destruct (orb _ _) eqn:E.
 - exists (Change (k++l) d v (carry r t)).
   destruct (carry_pair r t) as [A B].
   cbn [before after snd instructions]. rewrite A,B,carry_index.
   rewrite !length_app,!assoc,<-!app_assoc. repeat split.
 - assert (Z:d=[] /\ v=[]).
   { destruct d,v;try discriminate;auto. }
   destruct Z as [-> ->]. cbn [app snd].
   exists (carry (k++l++r) t). destruct (carry_pair (k++l++r) t) as [A B].
   rewrite A,B,carry_index,!length_app,!assoc,<-!app_assoc. auto.
Qed.

Theorem true_positions cap ticket doc xs : forall x front notes tx,
 let old:=content doc in
 authorizedInputs old ticket x xs ->
 assemble cap ticket doc xs x front (front++skipn x old) notes=Some tx ->
 exists p,before p=skipn x old /\ after p=after (plan old x xs) /\
          notes++instructions x (length front) p=applied tx.
Proof.
 induction xs as [|i t IH];intros x front notes tx old G B.
 - cbn [assemble] in B. injection B as <-. exists (Tail (skipn x old)).
   cbn [instructions]. rewrite ScopeBoundaries.append_nil. repeat split.
 - destruct G as [L [R [Z [S [T [_ G]]]]]].
   cbn [assemble] in B.
   destruct (isCurrent _ _ _ _) in B;[|discriminate].
   destruct (orb _ _) in B;[discriminate|]. destruct (spliceable _ _ _ _ _) in B;[|discriminate].
   cbn [negb] in B. unfold nativeReplace in B.
   destruct (permits _ _ _ _) in B;[|discriminate].
   fold old in B. rewrite S,(count_gap R),T in B. cbn [negb] in B.
   set (a:=first i) in *. set (z:=past i) in *.
   set (k:=selected old x (a-x)). set (d:=selected old a (z-a)).
   assert (K:length k=a-x).
   { unfold k. apply SourceCall.selected_size. rewrite (count_gap L). apply le_bool. exact (trans R Z). }
   assert (D:length d=z-a).
   { unfold d. apply SourceCall.selected_size. rewrite (count_gap R). now apply le_bool. }
   pose proof (concat_skipn old x (a-x)) as A. rewrite (count_gap L) in A. fold k in A.
   pose proof (concat_skipn old a (z-a)) as H. rewrite (count_gap R) in H. fold d in H.
   assert (F:front++skipn x old=(front++k)++d++skipn z old) by now rewrite A,H,app_assoc.
   assert (J:length old=a+length (d++skipn z old)).
   { rewrite <-H,consumed by (apply le_bool;exact (trans R Z)). symmetry. apply count_gap,trans with z;assumption. }
   fold k d in B. rewrite F,(base_at _ _ _ _ _ J) in B.
   set (work:=trim _ _ _ _ _ _) in B.
   assert (P:fst work=(front++k++value i)++skipn z old).
   { unfold work. rewrite actual_trim. now rewrite <-!app_assoc. }
   remember work as pair eqn:W. destruct pair as [bytes applied_].
   cbn [fst] in P. rewrite P in B.
   destruct (IH z (front++k++value i) applied_ tx G B) as [q [U [V N]]].
   pose proof (attach x (length front) notes k d (value i)
       ((front++k)++d++skipn z old) q) as Y.
   cbv zeta in Y. rewrite K,(count_gap L),D,(count_gap R) in Y.
   unfold work in W. rewrite length_app,K in W. rewrite <-W in Y.
   destruct Y as [p [X [Out C]]]. exists p. split.
   + rewrite A,H,X,U. reflexivity.
   + split;[exact (eq_trans Out (f_equal (fun more=>k++value i++more) V))|].
     rewrite !length_app,assoc,K in N. exact (eq_trans C N).
Qed.
Print Assumptions true_positions.
