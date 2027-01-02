(* All splice positions refer to the old tree. This derivation uses the
   two splits, then the two joins, in the production evaluation order. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor Selection Rank FenceLookup
  RankProgram NativeRank TreeProgram Balance Bridge Partitions BuildTree.
Set Implicit Arguments.

Definition joinCost h := S (h+S h).
Definition spliceCost h z :=
  pathCost h+pathCost h+(joinCost (Nat.max h z)+joinCost (S (Nat.max h z))).

Require Import Kernel Damage.
(* A negative signed parameter maps to None. An out-of-bounds call to
   the public adapter is rejected before either unique_ptr is moved. *)
Definition rankAllowed limit t start count incoming :=
  match start,count with
  | Some a,Some n =>
    nodes t<=limit /\ a<=nodes t /\ n<=nodes t-a /\
    nodes t-n+nodes incoming<=limit
  | _,_ => False end.
Lemma capacity total a n k limit :
  Kernel.spliceable total a n k limit=true <->
  total<=limit /\ a<=total /\ n<=total-a /\ total-n+k<=limit.
Proof.
  unfold Kernel.spliceable. split.
  - intro H. repeat match goal with
      | H:(andb _ _=true) |- _ => apply Damage.andb_iff in H; destruct H
    end. repeat split;apply le_bool;auto using add_within.
  - intros [U [A [N F]]].
    assert (D:n<=total).
    { apply le_bool. eapply leb_chain;[exact (proj1 (le_bool _ _) N)|].
      pose proof (le_plus (total-a) a) as P. rewrite comm,(split_order _ _ (proj1 (le_bool _ _) A)) in P. exact P. }
    repeat match goal with |- andb _ _=true => apply Damage.andb_iff; split end; try (apply le_bool;assumption).
    + apply le_bool. exact (trans (plus_left _ k) F).
    + apply suffix_fits,le_bool,F.
Qed.

(* Reachability includes edits that leave the number of rows unchanged,
   replacements by arbitrary runs and rejected ranges. No hypothesis that
   the caller supplies a balanced final tree, or any tree at all. *)
Inductive Instruction :=
| SetFlag (i:nat) (eligible:bool)
| ReplaceRows (at_ removed:option nat) (base n:nat) (classify:nat->bool).
Definition rowAction limit t op :=
  match op with
  | SetFlag i b => nativeModify t i b
  | ReplaceRows a n base count f =>
    match generate f count base count with
    | None => t
    | Some incoming =>
      match nativeSplice limit t a n incoming with
      | None=>t
      | Some (output,_,_)=>output
      end
    end
  end.

Fixpoint editRows limit t ops :=
  match ops with
  | []=>t
  | op::rest=>editRows limit (rowAction limit t op) rest
  end.
