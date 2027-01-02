(* Linear oracle: inspect every earlier row in source order. Use neither
   the node's saved rank nor any subtree eligibility or skip conditions.
   Compare to the concrete, rank-relative C++ control flow in RankProgram. *)
Require Import Kernel EditRender Operations Rendering StringEditor NativeEdit
  Selection Restriction Rank FenceLookup RankProgram.
Set Implicit Arguments.
Fixpoint linear t base low : option nat :=
  match t with
  | Leaf => None
  | Node l _ b r =>
    let mid:=base+nodes l in
    match linear l base low with
    | Some i => Some i
    | None => if b then if Nat.leb low mid then Some mid else linear r (S mid) low
              else linear r (S mid) low
    end
  end.

(* Build the rank interval [base,base+nodes) directly from subtree
   counts. A single replacement cannot change this numbering. *)
Fixpoint number t base :=
  match t with
  | Leaf => Leaf
  | Node l _ b r =>
    let mid:=base+nodes l in
    Node (number l base) mid b (number r (S mid))
  end.

Lemma earlier_bound i mid : Nat.ltb i mid=true -> Nat.leb mid i=false.
Proof. unfold Nat.ltb. revert mid. induction i;intros [|mid];simpl;try discriminate;auto. Qed.

Definition boundaryOK base low from :=
  match from with None=>Nat.leb low base=true | Some lower=>lower=low end.
