(* The lower limit can cut a subtree in two. Count both the attempted
   descent into that partial subtree AND backtracking into the next one.
   No assumption that the operator widths are bounded by three or four. *)
Require Import Rank Kernel Rendering StringEditor EditRender.
Set Implicit Arguments.
Inductive Tree :=
| Leaf
| Node (l:Tree) (rank:nat) (eligible:bool) (r:Tree).

(* Logical value of the stored subtree summary. One machine lookup.
   opener_pruning and closer_pruning justify the min/max implementation. *)
Fixpoint possible t :=
  match t with Leaf => false | Node l _ b r => orb (possible l) (orb b (possible r)) end.
Fixpoint levels t :=
  match t with Leaf => 0 | Node l _ _ r => S (Nat.max (levels l) (levels r)) end.
Fixpoint leaves t :=
  match t with Leaf => 1 | Node l _ _ r => leaves l + leaves r end.

(* An absent lower bound means all ranks in this subtree are admissible. *)
Definition allowed (from:option nat) i :=
  match from with None => true | Some a => Nat.leb a i end.
Definition chooseFirst (first:option nat) rank (eligible:bool) right :=
  match first with
  | Some n => Some n
  | None => if eligible then Some rank else right
  end.
Fixpoint exhaustive t from :=
  match t with
  | Leaf => None
  | Node l i b r =>
    if allowed from i
    then chooseFirst (exhaustive l from) i b (exhaustive r None)
    else exhaustive r from
  end.

(* The cost is the number of inspected nodes, including empty children.
   If a lower bound equals the root rank, charging the empty left search
   also covers the implementation which skips that call. *)
Definition Result := (option nat * nat)%type.
Definition miss : Result := (None,1).
Definition step (z:Result) : Result := (fst z,S (snd z)).
Definition follow (left:Result) i (b:bool) (right:Result) : Result :=
  match fst left with
  | Some _ => step left
  | None => if b then (Some i,S (snd left))
            else (fst right,S (snd left + snd right))
  end.
Fixpoint seek t from : Result :=
  match t with
  | Leaf => miss
  | Node l i b r =>
    if possible t then
      if allowed from i then follow (seek l from) i b (seek r None)
      else step (seek r from)
    else miss
  end.
Lemma all_miss t : possible t=false -> forall from, exhaustive t from=None.
Proof.
  induction t as [|l L i b r R]; [reflexivity|].
  cbn [possible exhaustive]. destruct (possible l),b,(possible r);
    intros E from; try discriminate; rewrite ?L,?R; try reflexivity;
    now destruct (allowed from i).
Qed.
Theorem first_eligible t : forall from, fst (seek t from)=exhaustive t from.
Proof.
  induction t as [|l L i b r R]; intro from; [reflexivity|].
  cbn [seek]. destruct (possible (Node l i b r)) eqn:P.
  - cbn [exhaustive]. destruct (allowed from i).
    + unfold follow. rewrite L. destruct (exhaustive l from) eqn:E.
      * exact (eq_trans (L from) E).
      * destruct b; [reflexivity|exact (R None)].
    + exact (R from).
  - symmetry. now apply all_miss.
Qed.

Lemma max_l a b : a <= Nat.max a b.
Proof. revert b. induction a; intros [|b]; simpl; auto using le_n,le_n_S,le_0_n. Qed.
Lemma max_r a b : b <= Nat.max a b.
Proof. revert b. induction a; intros [|b]; simpl; auto using le_n,le_n_S,le_0_n. Qed.
Definition two h := S (h+h).
Definition four h := S (two h + two h).
Lemma two_increases a b : a <= b -> two a <= two b.
Proof. intros H. exact (le_n_S _ _ (plus_both H H)). Qed.
Lemma four_increases a b : a <= b -> four a <= four b.
Proof. intros H. exact (le_n_S _ _ (plus_both (two_increases H) (two_increases H))). Qed.
Lemma two_step h : two (S h)=S (S (two h)).
Proof. unfold two. simpl. now rewrite <-plus_n_Sm. Qed.
Lemma four_step h : four (S h)=S (S (S (S (four h)))).
Proof. unfold four. rewrite two_step. cbn [Nat.add]. now rewrite <- !plus_n_Sm. Qed.
Lemma cheap h : 1 <= two h.
Proof. apply le_n_S. apply le_0_n. Qed.
Lemma deep h : two h <= four h.
Proof. apply le_S,plus_left. Qed.

Lemma failed_full t : fst (seek t None)=None -> snd (seek t None)=1.
Proof.
  induction t as [|l L i b r R]; [reflexivity|].
  cbn [seek allowed]. destruct (possible (Node l i b r)) eqn:P; [|reflexivity].
  assert (hit : forall u, fst (seek u None)=None -> possible u=false).
  { clear. intro u. rewrite first_eligible. induction u as [|a A n enabled c C]; [reflexivity|].
    cbn [exhaustive allowed possible].
    destruct (exhaustive a None) eqn:D; [discriminate|].
    destruct enabled; [discriminate|]. intro E. now rewrite (A eq_refl),(C E). }
  unfold follow. destruct (fst (seek l None)) eqn:A.
  - unfold step. simpl. rewrite A. discriminate.
  - destruct b; [discriminate|]. simpl. intro B. cbn [possible] in P.
    now rewrite (hit _ A),(hit _ B) in P.
Qed.

Lemma full_cost t : snd (seek t None) <= two (levels t).
Proof.
  induction t as [|l L i b r R]; [constructor|].
  cbn [levels seek allowed]. rewrite two_step.
  destruct (possible (Node l i b r)); [|apply le_S,le_S,cheap].
  unfold follow. destruct (fst (seek l None)) eqn:E.
  - cbn [step snd]. apply le_S,le_n_S.
    exact (trans L (two_increases (max_l _ _))).
  - rewrite (failed_full l E). destruct b.
    + cbn [snd]. apply le_n_S,le_S,cheap.
    + cbn [snd Nat.add]. apply le_n_S,le_n_S.
      exact (trans R (two_increases (max_r _ _))).
Qed.

Lemma failed_cost t : forall from,
  fst (seek t from)=None -> snd (seek t from)<=two (levels t).
Proof.
  induction t as [|l L i b r R]; intro from; [now intros|].
  cbn [levels seek]. rewrite two_step.
  destruct (possible (Node l i b r)); [|intros; apply le_S,le_S,cheap].
  destruct (allowed from i).
  - unfold follow. destruct (fst (seek l from)) eqn:E.
    + unfold step. cbn [fst]. rewrite E. discriminate.
    + destruct b; [discriminate|]. cbn [fst snd]. intro H.
      rewrite (failed_full r H),<-plus_n_Sm,<-plus_n_O. apply le_n_S,le_n_S.
      exact (trans (L from E) (two_increases (max_l _ _))).
  - cbn [step fst snd]. intro H. apply le_S,le_n_S.
    exact (trans (R from H) (two_increases (max_r _ _))).
Qed.

Theorem search_cost t : forall from, snd (seek t from)<=four (levels t).
Proof.
  induction t as [|l L i b r R]; intro from.
  - exact (trans (cheap _) (deep _)).
  - cbn [levels seek]. rewrite four_step.
    destruct (possible (Node l i b r)).
    2: { apply le_S,le_S,le_S,le_S. exact (trans (cheap _) (deep _)). }
    destruct (allowed from i).
    + unfold follow. destruct (fst (seek l from)) eqn:E.
      * cbn [step snd]. apply le_S,le_S,le_S,le_n_S.
        exact (trans (L from) (four_increases (max_l _ _))).
      * destruct b.
        -- cbn [snd]. apply le_S,le_S,le_S,le_n_S.
           exact (trans (L from) (four_increases (max_l _ _))).
        -- cbn [snd]. apply le_S,le_S,le_S,le_S. unfold four. apply le_n_S.
           apply plus_both.
           ++ exact (trans (failed_cost l from E) (two_increases (max_l _ _))).
           ++ exact (trans (full_cost r) (two_increases (max_r _ _))).
    + cbn [step snd]. apply le_S,le_S,le_S,le_n_S.
      exact (trans (R from) (four_increases (max_r _ _))).
Qed.
Theorem logarithmic t n from :
  AVL (levels t) (leaves t) -> leaves t = S n ->
  exists h, floorBound h <= S n /\ snd (seek t from) <= four h.
Proof.
  intros A E. exists (levels t). split.
  - rewrite <-E. exact (height_bound A).
  - apply search_cost.
Qed.
Print Assumptions first_eligible.
Print Assumptions logarithmic.

(* Updating a pre-tokenized operator never descends into both children:
   only summaries along the rank path can change. Composition is a fixed
   number of min/max operations, independent of the delimiter width. *)
Fixpoint updateVisits t wanted :=
  match t with
  | Leaf => 0
  | Node l i b r =>
     if Nat.eqb i wanted then 1
     else if Nat.ltb wanted i then S (updateVisits l wanted)
          else S (updateVisits r wanted)
  end.
Theorem summary_update t pos :
  updateVisits t pos <= levels t.
Proof.
  induction t as [|l L i b r R]; [constructor|].
  cbn [levels updateVisits]. destruct (Nat.eqb i pos).
  - apply le_n_S,le_0_n.
  - destruct (Nat.ltb pos i); apply le_n_S.
    + exact (trans L (max_l _ _)).
    + exact (trans R (max_r _ _)).
Qed.
Theorem search_and_update t n from pos :
  AVL (levels t) (leaves t) -> leaves t <= S n ->
  exists h, floorBound h<=S n /\
    snd (seek t from) <= four h /\ updateVisits t pos <= h.
Proof.
  intros A N. exists (levels t). split.
  - exact (trans (height_bound A) N).
  - split; [apply search_cost|apply summary_update].
Qed.
Print Assumptions search_and_update.

(* Execute the mutation, rather than bounding only its putative search.
   An implicit rank is the starting rank plus the size of the left child.
   Writing a classification at that rank changes no structure or neighbour.
   Eligibility is the per-query projection of a marker at any width. *)
Fixpoint changeOne t pos flag :=
  match t with
  | Leaf => Leaf
  | Node l i b r =>
    if Nat.eqb i pos then Node l i flag r
    else if Nat.ltb pos i then Node (changeOne l pos flag) i b r
         else Node l i b (changeOne r pos flag)
  end.
Fixpoint lookupAt t pos :=
  match t with
  | Leaf => None
  | Node l i b r =>
    if Nat.eqb i pos then Some b
    else if Nat.ltb pos i then lookupAt l pos else lookupAt r pos
  end.
Theorem unchanged_structure t pos flag :
  levels (changeOne t pos flag) = levels t /\ leaves (changeOne t pos flag) = leaves t.
Proof.
  induction t as [|l [LH LN] i b r [RH RN]];[split;reflexivity|].
  cbn [changeOne]. destruct (Nat.eqb i pos), (Nat.ltb pos i);
    cbn [levels leaves]; now rewrite ?LH,?LN,?RH,?RN.
Qed.
Theorem changed_rank t pos flag :
  lookupAt (changeOne t pos flag) pos =
  match lookupAt t pos with None => None | Some _ => Some flag end.
Proof.
  induction t as [|l L i b r R]; [reflexivity|].
  cbn [lookupAt changeOne].
  destruct (Nat.eqb i pos) eqn:E, (Nat.ltb pos i) eqn:H;
    cbn [lookupAt];rewrite E;try rewrite H;auto.
Qed.
Theorem untouched_rank t pos other flag : pos<>other ->
  lookupAt (changeOne t pos flag) other = lookupAt t other.
Proof.
  intro different. induction t as [|l L i b r R];[reflexivity|].
  cbn [lookupAt changeOne]. destruct (Nat.eqb i pos) eqn:E.
  - cbn [lookupAt]. destruct (Nat.eqb i other) eqn:K;[|reflexivity].
    apply eqb_true in E,K. now subst.
  - destruct (Nat.ltb pos i);cbn [lookupAt];
      destruct (Nat.eqb i other),(Nat.ltb other i);auto.
Qed.
Theorem modify_then_pair t n pos flag from :
  AVL (levels t) (leaves t) -> leaves t <= S n ->
  let next:=changeOne t pos flag in
  AVL (levels next) (leaves next) /\
  fst (seek next from)=exhaustive next from /\
  (forall i, pos<>i -> lookupAt next i=lookupAt t i) /\
  floorBound (levels t)<=S n /\
  updateVisits t pos<=levels t /\ snd (seek next from)<=four (levels t).
Proof.
  intros A B. cbn zeta. destruct (unchanged_structure t pos flag) as [H C].
  rewrite H,C. split;[assumption|]. split;[apply first_eligible|].
  split;[intros;apply untouched_rank;assumption|].
  split;[exact (trans (height_bound A) B)|].
  split;[apply summary_update|]. rewrite <- H. apply search_cost.
Qed.
Print Assumptions changed_rank.
Print Assumptions modify_then_pair.

(* A witness about heights must hold at every branch of the concrete
   tree, not only at the root. The costs below apply again after each
   point mutation, independently of which rows were previously changed. *)
Definition adjacent x y := x=y \/ x=S y \/ y=S x.
Fixpoint balanced t : Prop :=
  match t with
  | Leaf => True
  | Node l _ _ r =>
    balanced l /\ balanced r /\ adjacent (levels l) (levels r)
  end.
Lemma max_same i : Nat.max i i=i.
Proof. induction i;simpl;auto. Qed.
Lemma max_step i : Nat.max i (S i)=S i /\ Nat.max (S i) i=S i.
Proof.
  induction i as [|i [L R]];[now split|].
  change (S (Nat.max i (S i))=S (S i) /\ S (Nat.max (S i) i)=S (S i)).
  now rewrite L,R.
Qed.
Theorem full_height t : balanced t -> AVL (levels t) (leaves t).
Proof.
  induction t as [|l L i b r R]; [intro;apply Rank.Empty|].
  intros [A [B D]]. specialize (L A). specialize (R B). cbn [levels leaves].
  destruct D as [Eq|[Lt|Gt]].
  - rewrite Eq,max_same. rewrite Eq in L. now apply Equal.
  - rewrite Lt,(proj2 (max_step _)). rewrite Lt in L. now apply TallLeft.
  - rewrite Gt,(proj1 (max_step _)). rewrite Gt in R. now apply TallRight.
Qed.
Theorem balanced_change t pos flag : balanced t -> balanced (changeOne t pos flag).
Proof.
  induction t as [|l L i b r R];[now intros|].
  intro B. cbn [changeOne]. destruct (Nat.eqb i pos);[exact B|].
  destruct B as [A [B D]]. destruct (Nat.ltb pos i); cbn [balanced];
    rewrite (proj1 (unchanged_structure _ pos flag));auto.
Qed.
Theorem logarithmic_after_edit t n pos flag from :
  balanced t -> leaves t <= S n ->
  let next:=changeOne t pos flag in
  balanced next /\ leaves next <= S n /\
  fst (seek next from)=exhaustive next from /\
  exists h, floorBound h<=S n /\ updateVisits t pos<=h /\ snd (seek next from)<=four h.
Proof.
  intros A N. cbn zeta.
  destruct (modify_then_pair t pos flag from (full_height t A) N) as [_ [L [_ D]]].
  split;[now apply balanced_change|]. rewrite (proj2 (unchanged_structure _ _ _)).
  split;[assumption|]. split; [exact L|]. exists (levels t);exact D.
Qed.
Print Assumptions logarithmic_after_edit.
