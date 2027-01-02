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

(* A primary fragment preceded by dependents exchanges only its row
   payload. Its owner includes the selection, grant, epoch and version.
   No hypothesis about repeated text or the relative position of the
   first dependent is needed. *)

Section Sparse.
Variable A:Type.
(* A schedule is a list of gaps and owned slices in the order of the
   document. At a dependency the old and live slices coincide. The proof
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

End Sparse.

(* The actual input to foldDependents is now a sequence of row groups.
   Endpoints are exclusive; two touching groups never overlap. *)
Require Import FenceLookup Bridge.
Fixpoint grouped (xs:list Group) :=
  match xs with
  | []=>True
  | g::gs=>left g<right g /\ (forall r, member r gs -> right g<=left r) /\ grouped gs
  end.
Lemma minL a b : Nat.min a b<=a.
Proof. revert b. induction a;intros [|b];cbn;auto using le_0_n,le_n_S. Qed.
Lemma minR a b : Nat.min a b<=b.
Proof. revert b. induction a;intros [|b];cbn;auto using le_0_n,le_n_S. Qed.
Lemma lowerMin a b n : n<=a -> n<=b -> n<=Nat.min a b.
Proof.
  revert a b. induction n;intros [|a] [|b] A B;try apply le_0_n;
    try solve [inversion A|inversion B].
  cbn. apply le_n_S,IHn;apply le_S_n;assumption.
Qed.

Definition containsGroup c g := lo c<=left g /\ right g<=hi c.
Definition separateGroup c g := right g<=lo c \/ hi c<=left g.

(* Compare each group's membership only against the initial union. The
   accumulator changes as a whole dependency is absorbed, but disjoint
   source intervals cannot turn an initial rejection into a late hit. *)
Fixpoint volume (size:Group->nat) c xs :=
  match xs with
  | []=>0
  | g::gs=>if outside c g then volume size c gs else size g+volume size c gs
  end.

(* Construction by the live document traversal. The gap before each
   group may be empty. before and after counts are positive because
   each selected interval and each parsed document has a first block. *)
Inductive Layout :=
  | Done
  | Include (gap inputTail resultTail:nat) (more:Layout).
Fixpoint describe base layout :=
  match layout with
  | Done=>[]
  | Include gap a b more=>
      let i:=base+gap in
      group i (S a) (S b)::describe (i+S a) more
  end.

(* No physical definition row is a client. The definition may absorb
   one additional neighbour, possibly an end of a group. Prove that
   the signed C++ growth expression is strictly positive, even when
   every participating group collapses to a single block. *)

(* Closed projections use the same restore primitive as replay. The
   temporary captured document's first rank is zero, not a rank in
   the destination. Preserve both sides even when lengths differ. *)
Section Projection.
Variable A:Type.
Definition closedInstall parsed live first count (next doc:list A) :=
  if installClosed parsed live then
    Some (replayParts [span first next count] doc)
  else None.

End Projection.
