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

Lemma max_l a b : a <= Nat.max a b.
Proof. revert b. induction a; intros [|b]; simpl; auto using le_n,le_n_S,le_0_n. Qed.
Lemma max_r a b : b <= Nat.max a b.
Proof. revert b. induction a; intros [|b]; simpl; auto using le_n,le_n_S,le_0_n. Qed.
Definition two h := S (h+h).
Definition four h := S (two h + two h).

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
