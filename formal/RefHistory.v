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
Lemma expandLimits groups : forall c,
  lo (folded c groups)<=lo c /\ hi c<=hi (folded c groups).
Proof.
  induction groups as [|g gs IH];intro c;[now split|].
  cbn [folded]. unfold advance. destruct (outside c g);[apply IH|].
  destruct (IH (widen c g)) as [L H]. split.
  - exact (trans L (minL _ _)).
  - exact (trans (max_l _ _) H).
Qed.
Lemma too_early c g : outside c g=false -> lo c<right g.
Proof.
  unfold outside. destruct (Nat.leb (hi c) _);[discriminate|].
  intro E. destruct (Nat.ltb (lo c) (right g)) eqn:T.
  - exact (proj2 (le_bool _ _) T).
  - apply less_true in T. rewrite T in E. discriminate.
Qed.
Lemma unaltered_later c g h :
  right g<=left h -> outside (advance c g) h=outside c h.
Proof.
  intro B. unfold advance. destruct (outside c g) eqn:D;[reflexivity|].
  pose proof (too_early c g D) as K.
  assert (N:lo c<right h) by (exact (trans (trans K B) (plus_left _ _))).
  assert (always:forall p, p<=lo c -> Nat.leb (right h) p=false).
  { intros p P. destruct (Nat.leb _ _) eqn:T;[|reflexivity].
    apply le_bool in T. exfalso. exact (no_cycle (trans N (trans T P))). }
  unfold outside. cbn [widen lo hi].
  rewrite (always _ (minL _ _)),(always _ (le_n _)).
  destruct (Nat.leb (hi c) (left h)) eqn:L.
  - apply le_bool in L. now rewrite (proj1 (le_bool _ _) (max_up L B)).
  - destruct (Nat.leb (Nat.max (hi c) (right g)) (left h)) eqn:Q;[|reflexivity].
    apply le_bool in Q. rewrite (proj1 (le_bool _ _) (trans (max_l _ _) Q)) in L. discriminate.
Qed.
Lemma left_disjoint xs : forall c n, n<=lo c ->
  (forall g, member g xs -> n<=left g) -> n<=lo (folded c xs).
Proof.
  induction xs as [|x xs IH];intros c n E L;[exact E|].
  cbn [folded]. apply IH;[|intros g G;apply L;now right].
  unfold advance. destruct (outside c x);[exact E|].
  apply lowerMin;[exact E|apply L;now left].
Qed.
Lemma right_disjoint c xs :
  (forall g, member g xs -> hi c<=left g) -> folded c xs=c.
Proof.
  induction xs as [|x xs IH];intro L;[reflexivity|].
  cbn [folded]. unfold advance,outside at 1.
  rewrite (proj1 (le_bool _ _) (L x (or_introl eq_refl))).
  apply IH. intros g G. apply L. now right.
Qed.
Definition containsGroup c g := lo c<=left g /\ right g<=hi c.
Definition separateGroup c g := right g<=lo c \/ hi c<=left g.
Theorem closure_groups xs : grouped xs -> forall c g, member g xs ->
  if outside c g then separateGroup (folded c xs) g
  else containsGroup (folded c xs) g.
Proof.
  induction xs as [|x xs IH];[cbn;tauto|].
  intros [P [O G]] c g [E|M];cbn [folded].
  - subst g. unfold advance. destruct (outside c x) eqn:D.
    + unfold outside in D. destruct (Nat.leb (hi c) (left x)) eqn:R.
      * apply le_bool in R. unfold separateGroup. right.
        rewrite right_disjoint;[assumption|].
        intros y Y. exact (trans R (trans (plus_left _ _) (O y Y))).
      * cbn [orb] in D. apply le_bool in D. left. apply left_disjoint;assumption.
    + destruct (expandLimits xs (widen c x)) as [L R].
      split;[exact (trans L (minR _ _))|exact (trans (max_r _ _) R)].
  - specialize (IH G (advance c x) g M). now rewrite (unaltered_later c x g (O g M)) in IH.
Qed.
Theorem all_or_none xs : grouped xs ->
  forall c g, member g xs ->
  independent (folded c xs) g=outside c g.
Proof.
  intro G. intros c g M.
  assert (P:left g<right g).
  { clear c. induction xs as [|x xs IH];[contradiction|].
    destruct G as [P [_ G]]. destruct M as [->|M];[assumption|auto]. }
  pose proof (@closure_groups xs G c g M) as K.
  unfold independent. destruct (outside c g).
  - destruct K as [A|A].
    + unfold Nat.ltb. now rewrite (proj1 (le_bool _ _) (trans P A)).
    + rewrite (proj1 (le_bool _ _) A). now destruct (Nat.ltb _ _).
  - destruct K as [A B]. apply le_bool in A. rewrite (less_false _ _ A).
    cbn [orb]. destruct (Nat.leb (hi (folded c xs)) (left g)) eqn:V;[|reflexivity].
    apply le_bool in V. exfalso. exact (no_cycle (trans P (trans B V))).
Qed.
Print Assumptions closure_groups.
Print Assumptions all_or_none.

(* Compare each group's membership only against the initial union. The
   accumulator changes as a whole dependency is absorbed, but disjoint
   source intervals cannot turn an initial rejection into a late hit. *)
Fixpoint volume (size:Group->nat) c xs :=
  match xs with
  | []=>0
  | g::gs=>if outside c g then volume size c gs else size g+volume size c gs
  end.
Lemma equal_volume size xs a b :
  (forall g, member g xs -> outside a g=outside b g) ->
  volume size a xs=volume size b xs.
Proof.
  induction xs as [|x xs IH];intro E;[reflexivity|].
  cbn [volume]. rewrite (E x (or_introl eq_refl)).
  rewrite IH;[reflexivity|intros g M;apply E;now right].
Qed.
Theorem dimensions xs : grouped xs -> forall c,
  removed (folded c xs)=removed c+volume beforeCount c xs /\
  produced (folded c xs)=produced c+volume afterCount c xs.
Proof.
  induction xs as [|x xs IH];intros G c;[cbn [folded volume];now rewrite <-!plus_n_O|].
  destruct G as [P [O G]]. specialize (IH G (advance c x)).
  assert (E:forall g, member g xs -> outside (advance c x) g=outside c g).
  { intros. apply unaltered_later, O. assumption. }
  rewrite (@equal_volume beforeCount xs _ _ E),(@equal_volume afterCount xs _ _ E) in IH.
  cbn [folded volume]. destruct IH as [R A]. rewrite R,A. unfold advance.
  destruct (outside c x);[auto|]. cbn [widen removed produced].
  now rewrite !StringEditor.assoc.
Qed.
Lemma exact_size xs first count prior replace :
  grouped xs ->
  let c:=seed first count prior replace in
  let w:=folded c xs in
  replacementSize count w=
     1+volume afterCount c xs+(hi w-lo w-count)-volume beforeCount c xs.
Proof.
  intros G c w. destruct (dimensions xs G c) as [R A]. unfold replacementSize.
  unfold w. rewrite R,A. reflexivity.
Qed.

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
Lemma valid_layout layout : forall base, grouped (describe base layout) /\
  forall g, member g (describe base layout) -> base<=left g.
Proof.
  induction layout as [|gap a b tail IH];intro base;[cbn;tauto|].
  cbn [describe]. destruct (IH (base+gap+S a)) as [G B].
  split.
  - split.
    + unfold right. cbn [left beforeCount]. rewrite <-plus_n_Sm. apply le_n_S,plus_left.
    + now split.
  - intros g [E|M].
    + subst g. apply plus_left.
    + eapply trans;[|exact (B g M)]. eapply trans;apply plus_left.
Qed.
Theorem no_partial_group layout base first count prior replace g :
  let xs:=describe base layout in let initial:=seed first count prior replace in
  let whole:=folded initial xs in
  member g xs ->
  (independent whole g=outside initial g /\
   (independent whole g=true -> separateGroup whole g) /\
   (independent whole g=false -> containsGroup whole g)).
Proof.
  intros xs c w M. pose proof (proj1 (valid_layout layout base)) as G.
  fold xs in G. pose proof (all_or_none xs G c g M) as K.
  pose proof (closure_groups xs G c g M) as L. fold w in K,L.
  now rewrite K;destruct (outside c g);intuition discriminate.
Qed.
Print Assumptions no_partial_group.
Print Assumptions exact_size.

Lemma retained_spec c xs g :
  member g (retainedGroups c xs) <-> member g xs /\ independent c g=true.
Proof.
  induction xs as [|x xs IH];[cbn;tauto|]. cbn [retainedGroups].
  destruct (independent c x) eqn:K;cbn [member];intuition congruence.
Qed.
Theorem registered_exactly_once xs c g :
  grouped xs ->
  (member g (retainedGroups (folded c xs) xs) <-> member g xs /\ outside c g=true).
Proof.
  intro G. split.
  - intro M. apply retained_spec in M. destruct M as [M I].
    split;[exact M|]. now rewrite <- (all_or_none xs G c g M).
  - intros [M O]. apply retained_spec. split;[assumption|].
    now rewrite (all_or_none xs G c g M).
Qed.
Lemma contents_fit xs c stop :
  grouped xs -> forall start, start<=stop ->
  (forall g, member g xs -> outside c g=false -> start<=left g /\ right g<=stop) ->
  start+volume beforeCount c xs <= stop.
Proof.
  induction xs as [|x xs IH];intros G a L F.
  - cbn [volume]. now rewrite <-plus_n_O.
  - destruct G as [P [O G]]. cbn [volume].
    destruct (outside c x) eqn:X.
    + apply IH;[exact G|exact L|]. intros g M. apply F. now right.
    + destruct (F x (or_introl eq_refl) X) as [A B]. rewrite StringEditor.assoc.
      eapply trans;[apply plus_both;[apply plus_both;[exact A|apply le_n]|apply le_n]|].
      apply IH;[exact G|exact B|]. intros g M H.
      split;[now apply O|exact (proj2 (F g (or_intror M) H))].
Qed.

(* No physical definition row is a client. The definition may absorb
   one additional neighbour, possibly an end of a group. Prove that
   the signed C++ growth expression is strictly positive, even when
   every participating group collapses to a single block. *)
Lemma reserved_space xs c stop at_ amount :
  grouped xs ->
  (forall g, member g xs -> right g<=at_ \/ at_+amount<=left g) ->
  at_+amount<=stop -> forall start, start<=at_ ->
  (forall g, member g xs -> outside c g=false -> start<=left g /\ right g<=stop) ->
  start+volume beforeCount c xs+amount<=stop.
Proof.
  induction xs as [|x xs IH];intros G disjoint E start F B.
  - cbn [volume]. rewrite <-plus_n_O. eapply trans;[|exact E]. now apply plus_both.
  - destruct G as [P [O G]]. destruct (outside c x) eqn:X.
    + cbn [volume]. rewrite X. eapply IH;[exact G| |exact E|exact F|].
      * intros g M. apply disjoint. now right.
      * intros g M. apply B. now right.
    + destruct (B x (or_introl eq_refl) X) as [L R].
      destruct (disjoint x (or_introl eq_refl)) as [past|future].
      * cbn [volume]. rewrite X,StringEditor.assoc.
        eapply trans;[apply plus_both;[apply plus_both;[apply plus_both;[exact L|apply le_n]|apply le_n]|apply le_n]|].
        apply IH;[exact G| |exact E|exact past|].
        -- intros g M. apply disjoint. now right.
        -- intros g M H. exact (conj (O g M) (proj2 (B g (or_intror M) H))).
      * rewrite <-StringEditor.assoc,(StringEditor.comm (volume _ _ _)),StringEditor.assoc.
        apply contents_fit;[repeat split;assumption| |].
        -- eapply trans;[|exact E]. now apply plus_both.
        -- intros g M D. split;[|exact (proj2 (B g M D))].
           eapply trans;[apply plus_both;[exact F|apply le_n]|].
           destruct M as [->|M];[exact future|].
           exact (trans (trans future (plus_left _ _)) (O g M)).
Qed.
Print Assumptions registered_exactly_once.
Print Assumptions reserved_space.

Lemma extent_available a n b : a+n<=b -> n<=b-a.
Proof.
  intro H. apply le_bool. pose proof (StringEditor.sub_le _ _ a (proj1 (le_bool _ _) H)) as K.
  now rewrite sub_plus in K.
Qed.
Lemma positive_clients xs c :
  (forall g, member g xs -> 0<afterCount g) ->
  0<volume beforeCount c xs -> 0<volume afterCount c xs.
Proof.
  induction xs as [|x xs IH];intros A B;[inversion B|].
  cbn [volume] in *. destruct (outside c x) eqn:O.
  - apply IH;[|exact B]. intros g M. apply A. now right.
  - exact (trans (A x (or_introl eq_refl)) (plus_left _ _)).
Qed.
Lemma reserve_output rows input payload count amount :
  input+amount<=rows -> count<=amount+1 ->
  (0<input -> 0<payload) -> input<=payload+(rows-count).
Proof.
  intros H C P. destruct input as [|n];[apply le_0_n|].
  assert (B:S n+count<=rows+payload).
  { eapply trans;[apply plus_both;[apply le_n|exact C]|]. rewrite StringEditor.assoc.
    apply plus_both;[exact H|apply P,le_n_S,le_0_n]. }
  assert (F:count<=rows).
  { eapply trans;[exact C|]. eapply trans;[|exact H].
    rewrite StringEditor.comm. apply plus_both;[apply le_n_S,le_0_n|apply le_n]. }
  rewrite StringEditor.comm in B.
  assert (X:count+(rows-count)=rows) by (apply Selection.split_order;now apply le_bool).
  replace (rows+payload) with (count+(rows-count+payload)) in B by now rewrite StringEditor.assoc,X.
  apply extent_available in B. rewrite sub_plus in B. now rewrite StringEditor.comm.
Qed.
Theorem projection_positive xs first count prior replace at_ amount :
  grouped xs ->
  (forall g, member g xs -> 0<afterCount g /\ (right g<=at_ \/ at_+amount<=left g)) ->
  first<=at_ -> at_+amount<=first+count -> count<=amount+1 ->
  let c:=seed first count prior replace in let w:=folded c xs in
  0<replacementSize count w /\
  removed w + replacementSize count w = 1+produced w+(hi w-lo w-count).
Proof.
  intros G C A B K c w.
  destruct (expandLimits xs c) as [L R]. fold w in L,R.
  assert (I:lo w<=at_) by (exact (trans L (trans (minL _ _) A))).
  assert (J:at_+amount<=hi w) by (exact (trans B (trans (max_l _ _) R))).
  assert (fits:lo w+volume beforeCount c xs+amount<=hi w).
  { apply reserved_space with (at_:=at_);auto.
    - intros g M. exact (proj2 (C g M)).
    - intros g M H. pose proof (closure_groups xs G c g M) as D. now rewrite H in D. }
  rewrite <-StringEditor.assoc in fits. apply extent_available in fits.
  destruct (dimensions xs G c) as [D P]. fold w in D,P.
  assert (Q:removed w<=produced w+(hi w-lo w-count)).
  { rewrite D,P. apply reserve_output with (amount:=amount);[exact fits|exact K|].
    apply positive_clients. intros g M. exact (proj1 (C g M)). }
  unfold replacementSize. cbn [Nat.add].
  assert (T:removed w<S (produced w+(hi w-lo w-count))) by now apply le_n_S.
  split.
  - apply extent_available. now rewrite <-plus_n_Sm,<-plus_n_O.
  - apply Selection.split_order,le_bool. now apply le_S.
Qed.
Print Assumptions projection_positive.

(* Closed projections use the same restore primitive as replay. The
   temporary captured document's first rank is zero, not a rank in
   the destination. Preserve both sides even when lengths differ. *)
Section Projection.
Variable A:Type.
Definition closedInstall parsed live first count (next doc:list A) :=
  if installClosed parsed live then
    Some (replayParts [span first next count] doc)
  else None.
Theorem closed_effect parsed live (pre old next tail:list A) :
  closedInstall parsed live (length pre) (length old) next (pre++old++tail)=
    if andb parsed live then Some (pre++next++tail) else None.
Proof.
  unfold closedInstall,installClosed.
  destruct (andb _ _);[|reflexivity]. cbn [replayParts rank prior replacing].
  rewrite read_prefix,<-length_app,(app_assoc pre old tail),read_after. reflexivity.
Qed.
End Projection.
Print Assumptions closed_effect.
