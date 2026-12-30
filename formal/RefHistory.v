(* The command owns one ordered family of fragments. Their old, live
   (post-input), and projected extents need not agree. No comparison of
   displayed strings is used to associate two rows. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rank Balance Rendering NativeEdit Restriction
               RefHistoryProgram.
Set Implicit Arguments.

Fixpoint member {A} (q:A) (xs:list A) :=
  match xs with []=>False | x::rest=>q=x \/ member q rest end.
Fixpoint increasing (xs:list nat) :=
  match xs with []=>True | x::rest=>
     (forall y, member y rest -> x<y) /\ increasing rest end.

Lemma insert_member q n xs :
  member q (sortedInsert n xs) <-> q=n \/ member q xs.
Proof.
  induction xs as [|x xs IH];[cbn;tauto|].
  cbn [sortedInsert]. destruct (Nat.ltb n x);[cbn;tauto|].
  destruct (Nat.eqb n x) eqn:E.
  - apply eqb_true in E. subst. cbn [member]. tauto.
  - cbn [member]. tauto.
Qed.
Lemma insert_order n xs : increasing xs -> increasing (sortedInsert n xs).
Proof.
  induction xs as [|x xs IH];[cbn;tauto|].
  intros [L R]. cbn [sortedInsert].
  destruct (Nat.ltb n x) eqn:D.
  - unfold Nat.ltb in D. apply le_bool in D. split;[|now split].
    intros y [->|M];[assumption|]. exact (trans D (le_S_n _ _ (le_S _ _ (L y M)))).
  - destruct (Nat.eqb n x) eqn:E;[now split|]. split;[|now apply IH].
    intros y M. apply insert_member in M. destruct M as [->|M];[|now apply L].
    assert (F:Nat.ltb x n=true).
    { destruct (Nat.ltb x n) eqn:K;[reflexivity|].
      apply less_true,le_bool in D,K.
      pose proof (both_way D K) as G. subst n. now rewrite self_equal in E. }
    exact (proj2 (le_bool _ _) F).
Qed.
Lemma canonical_set queries :
  increasing (canonical queries) /\
  forall n, member n (canonical queries) <-> member (Some n) queries.
Proof.
  induction queries as [|[x|] xs [H I]].
  - cbn;tauto.
  - split;[apply insert_order,H|]. intro n. cbn [canonical member].
    specialize (I n). pose proof (insert_member n x (canonical xs)). assert (n=x <-> Some n=Some x) by (split;congruence). tauto.
  - split;[exact H|]. intro n. cbn [canonical member]. specialize (I n). assert (Some n<>None) by discriminate. tauto.
Qed.
Lemma in_accepted start stop limit xs n :
  member n (accepted start stop limit xs) <->
  member n xs /\ freeRank start stop limit n=true.
Proof.
  induction xs as [|x xs IH];[cbn;tauto|]. cbn [accepted].
  destruct (freeRank start stop limit x) eqn:E;cbn [member];intuition congruence.
Qed.
Lemma accepted_order start stop limit xs :
  increasing xs -> increasing (accepted start stop limit xs).
Proof.
  induction xs as [|x xs IH];[cbn;tauto|].
  intros [L R]. cbn [accepted]. destruct (freeRank _ _ _ _);[|now apply IH].
  split;[|now apply IH]. intros y M. apply in_accepted in M. exact (L y (proj1 M)).
Qed.
Theorem normalized_intervals start width limit requests :
  increasing (extraRanks start width limit requests) /\
  forall n, member n (extraRanks start width limit requests) <->
    member (Some n) requests /\ n<limit /\ (n<start \/ start+width<=n).
Proof.
  unfold extraRanks. destruct (canonical_set requests) as [H E].
  split;[apply accepted_order,H|]. intro n. specialize (E n). pose proof (in_accepted start (start+width) limit (canonical requests) n) as M.
  unfold freeRank,lt,Nat.ltb in M|-*. pose proof (le_bool (S n) limit). pose proof (le_bool (S n) start). pose proof (le_bool (start+width) n).
  destruct (Nat.leb (S n) limit), (Nat.leb (S n) start), (Nat.leb (start+width) n);
    cbn [andb orb];intuition discriminate.
Qed.
Print Assumptions normalized_intervals.

(* A primary fragment preceded by dependents exchanges only its row
   payload. Its owner includes the selection, grant, epoch and version.
   No hypothesis about repeated text or the relative position of the
   first dependent is needed. *)
Theorem retained_head {A M:Type} (meta:M) (head:A) earlier later :
   let '(owner,first,rest):=attach meta head earlier later in
   owner=meta /\ first::rest=earlier++head::later.
Proof. now destruct earlier. Qed.
Print Assumptions retained_head.

Section Sparse.
Variable A:Type.
(* A schedule is a list of gaps and owned slices in the order of the
   document. At a dependency, the three slices are singletons. The proof
   below allows arbitrary sizes at every step, including a split caused
   by input that is consumed when the definition becomes well-formed. *)
Inductive Schedule :=
  | End (unmodified:list A)
  | Change (gap old live final:list A) (more:Schedule).
Inductive Phase := Old | Live | Final.
Definition choose phase (a b c:list A) :=
  match phase with Old=>a | Live=>b | Final=>c end.
Fixpoint unitsAt phase plan :=
  match plan with
  | End rest=>rest
  | Change gap a b c more=>gap++choose phase a b c++unitsAt phase more
  end.
Fixpoint snapshot phase replacement (base:nat) plan : list (Span A) :=
  match plan with
  | End _=>[]
  | Change gap a b c more=>
    let p:=base+length gap in
    let saved:=choose phase a b c in
    span p saved (length (choose replacement a b c)) ::
      snapshot phase replacement (p+length saved) more
  end.
(* Origin and current denote the ends of the immediately preceding
   protected span. No arithmetic on an unsigned negative shift is needed. *)
Fixpoint register origin current plan : list (Span A) :=
  match plan with
  | End _=>[]
  | Change gap a b c more=>
    let rankNow:=current+length gap in
    let p:=rebased current origin rankNow in
    span p a (length c) :: register (p+length a) (rankNow+length b) more
  end.
Lemma rebase_gap a b n : rebased a b (a+n)=b+n.
Proof. unfold rebased. now rewrite sub_plus. Qed.
Theorem registration plan : forall origin current,
  register origin current plan=snapshot Old Final origin plan.
Proof.
  induction plan;intros;[reflexivity|].
  cbn [register snapshot choose]. now rewrite rebase_gap,IHplan.
Qed.

Lemma read_prefix (front rest:list A) :
  firstn (length front) (front++rest)=front.
Proof. induction front;cbn [length firstn app];auto. now rewrite IHfront. Qed.
Lemma read_after (front rest:list A) :
  skipn (length front) (front++rest)=rest.
Proof. induction front;[reflexivity|exact IHfront]. Qed.

(* The inverse is read in full before any restore. Each offset sees
   exactly the prefix of the OTHER version, regardless of growth or
   shrinkage in intervening spans. *)
Theorem captured plan from to : forall (prefix:list A) base,
  captureInverse base (length prefix) (snapshot from to base plan)
     (prefix++unitsAt to plan) = snapshot to from (length prefix) plan.
Proof.
  induction plan as [rest|gap a b c more IH];intros pref base;[reflexivity|].
  cbn [snapshot captureInverse rank prior replacing unitsAt].
  rewrite rebase_gap, <-length_app, (app_assoc pref gap).
  rewrite read_after,read_prefix.
  rewrite <-length_app,(app_assoc (pref++gap) (choose to a b c)).
  now rewrite IH.
Qed.

(* The quoted text may be repeated, empty or be a single table cell.
   Replay in ascending order means each replacement uses its saved rank
   without reapplying the inverse capture shift. *)
Theorem replay_exact plan from to : forall (prefix:list A),
  replayParts (snapshot from to (length prefix) plan) (prefix++unitsAt to plan)
   = prefix++unitsAt from plan.
Proof.
  induction plan as [rest|gap a b c more IH];intro pref;[reflexivity|].
  cbn [snapshot replayParts rank prior replacing unitsAt].
  rewrite <-length_app,(app_assoc pref gap),read_prefix.
  rewrite <-!length_app,(app_assoc (pref++gap) (choose to a b c)),read_after.
  rewrite !(app_assoc pref gap),!(app_assoc (pref++gap) (choose from a b c)).
  now rewrite IH.
Qed.

Theorem one_undo_one_redo plan :
  let command:=register 0 0 plan in
  let after:=unitsAt Final plan in
  let inverse:=captureInverse 0 0 command after in
  let restored:=replayParts command after in
  restored=unitsAt Old plan /\
  replayParts inverse restored=after /\
  captureInverse 0 0 inverse restored=command.
Proof.
  cbn zeta. rewrite registration.
  assert (U:forall a b, replayParts (snapshot a b 0 plan) (unitsAt b plan)=unitsAt a plan)
    by (intros;exact (replay_exact plan a b [])).
  assert (I:forall a b, captureInverse 0 0 (snapshot a b 0 plan) (unitsAt b plan)=snapshot b a 0 plan)
    by (intros;exact (captured plan a b [] 0)).
  now rewrite !U,!I,U.
Qed.
End Sparse.
Print Assumptions registration.
Print Assumptions captured.
Print Assumptions one_undo_one_redo.
