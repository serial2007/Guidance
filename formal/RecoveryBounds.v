(* All visible locations can be wrong, including a stream where several
   unbound inputs cross the next hidden task marker or table annotation.
   Only already bound annotations carry immutable source authority. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Native Operations Rendering StringEditor NativeEdit
 Rank Selection Balance Restriction Damage Pieces Reload Lifetime WriteState
 MiddleProgram GapProgram GapBinding GapProgress.
Require Middle RefHistory Bridge PageSplice.

Lemma left_max a b : a<=Nat.max a b.
Proof. revert b. induction a;intros [|b];try apply le_0_n;[apply le_n|apply le_n_S,IHa]. Qed.
Lemma right_max a b : b<=Nat.max a b.
Proof. rewrite Bridge.max_comm. apply left_max. Qed.

(* These results supply a stopping condition for each unbounded while
   in C++ as well as the bounds of every intermediate index. *)
Lemma advance_until s high fuel : forall x,
 seam s high=true -> x<=high -> high<=x+fuel ->
 let i:=scan (fun j=>negb (seam s j)) S fuel x in
 x<=i /\ i<=high /\ seam s i=true.
Proof.
 induction fuel as [|n IH];intros x H L F.
 - rewrite <-plus_n_O in F. rewrite (both_way L F). auto using le_n.
 - cbn [scan]. destruct (seam s x) eqn:E;[cbn [negb];auto using le_n|].
   assert (T:x<high).
   { destruct (Nat.leb high x) eqn:B.
     - apply le_bool in B. rewrite (both_way L B) in E. congruence.
     - now apply PageSplice.opposite. }
   rewrite <-plus_n_Sm in F. destruct (IH (S x) H T F) as [A R].
   split;[exact (trans (le_S _ _ (le_n _)) A)|exact R].
Qed.
Lemma retreat_until s low fuel : forall x,
 seam s low=true -> low<=x -> x<=fuel ->
 let i:=scan (fun j=>negb (seam s j)) Nat.pred fuel x in
 low<=i /\ i<=x /\ seam s i=true.
Proof.
 induction fuel as [|n IH];intros x H L F.
 - inversion F;subst. inversion L;subst. auto using le_n.
 - cbn [scan]. destruct (seam s x) eqn:E;[cbn [negb];auto using le_n|].
   destruct x as [|x];[rewrite Middle.start_ok in E;discriminate|].
   assert (T:low<=x) by (inversion L;subst;[congruence|assumption]).
   destruct (IH x H T (le_S_n _ _ F)) as [A [B D]]. split;[exact A|].
   split;[exact (le_S _ _ B)|exact D].
Qed.
Theorem inward_pair source floor top l r :
 floor<=top -> top<=length source -> seam source top=true ->
 l<=top -> r<=top ->
 let a:=inward source S (Nat.max floor l) in
 let z:=inward source Nat.pred (Nat.max a r) in
 floor<=a /\ a<=z /\ z<=top /\ seam source a=true /\ seam source z=true.
Proof.
 intros F H T L R a z.
 assert (M:top<=Nat.max floor l+length source) by (rewrite comm;exact (trans H (plus_left _ _))).
 pose proof (advance_until source top (length source) (Nat.max floor l)
    T (max_up F L) M) as [A [B K]].
 fold a in A,B,K.
 pose proof (retreat_until source a (length source) (Nat.max a r) K (left_max _ _)
    (trans (max_up B R) H)) as [X [Y Z]].
 split;[exact (trans (left_max _ _) A)|]. split;[exact X|].
 split;[exact (trans Y (max_up B R))|auto].
Qed.

Fixpoint reservations source ticket floor xs :=
 match xs with
 | []=>floor<=length source
 | Fixed a z _ obs::rest=>
    floor<=a /\ a<=z /\ z<=length source /\ seam source a=true /\ seam source z=true /\
    unchanged ticket obs /\ reservations source ticket z rest
 | Visible _ _ _ obs::rest=>unchanged ticket obs /\ reservations source ticket floor rest end.
Inductive Bounded source ticket : nat->list Pending->Prop:=
 | endAt : Bounded source ticket (length source) []
 | hold a z w obs top rest :
   a<=z -> seam source a=true -> seam source z=true -> unchanged ticket obs ->
   z<=top ->Bounded source ticket top rest ->
   Bounded source ticket a (Fixed a z w obs::rest)
 | clip l r f obs top rest :
   l<=top -> r<=top -> unchanged ticket obs -> Bounded source ticket top rest ->
   Bounded source ticket top (Visible l r f obs::rest).
Lemma upper_bound source ticket top rest :
 Bounded source ticket top rest ->top<=length source /\ seam source top=true.
Proof.
 intro H. induction H;[split;[apply le_n|apply Middle.end_ok]| |assumption].
 split;[eapply trans;[eassumption|eapply trans;[eassumption|exact (proj1 IHBounded)]]|assumption].
Qed.
Theorem reverse_pass source ticket xs : forall floor,
 reservations source ticket floor xs ->
 let '(top,ys):=upper xs (length source) in
 floor<=top /\ Bounded source ticket top ys.
Proof.
 induction xs as [|[a z w obs|l r f obs] t IH];intros floor V.
 - split;[exact V|constructor].
 - destruct V as [A [B [Z [G [D [X T]]]]]].
   specialize (IH z T). cbn [upper]. destruct (upper _ _) as [cap ys].
   split;[exact A|]. destruct IH as [U K]. exact (hold _ _ _ _ _ _ _ _ B G D X U K).
 - destruct V as [X T]. specialize (IH floor T).
   cbn [upper]. destruct (upper _ _) as [cap ys]. destruct IH as [F B].
   split;[exact F|]. constructor;auto using RefHistory.minR.
Qed.

Theorem forward_pass source ticket top xs :
 Bounded source ticket top xs ->forall floor, floor<=top ->
 authorizedInputs source ticket floor (bindLeft source floor xs).
Proof.
 intro H. induction H;intros floor L;[exact L| |].
 - pose proof (upper_bound _ _ _ _ H4) as [B _]. cbn [bindLeft authorizedInputs].
   split;[exact L|]. split;[exact H|]. split;[exact (trans H3 B)|]. auto.
 - destruct (upper_bound _ _ _ _ H2) as [B S].
   destruct (inward_pair _ _ _ _ _ L B S H H0) as [A [D [Z [P Q]]]].
   split;[exact A|]. split;[exact D|]. split;[exact (trans Z B)|].
   split;[exact P|]. split;[exact Q|]. split;[exact H1|now apply IHBounded].
Qed.
Theorem actual_bounds source ticket xs :
 reservations source ticket 0 xs ->
 authorizedInputs source ticket 0 (bindRecovery source xs).
Proof.
 intro R. pose proof (reverse_pass source ticket xs 0 R) as H.
 unfold bindRecovery. destruct (upper _ _) as [top ts]. destruct H as [A B].
 exact (forward_pass _ _ _ _ B 0 A).
Qed.
Print Assumptions actual_bounds.
