(* A rank split rebuilds a path with one bridge at each level. Charging
   the full height for each bridge would give a quadratic-in-height bound.
   Charge instead the increase of its result height. These terms cancel
   between recursive levels, for arbitrary successive split positions. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations Rendering StringEditor NativeEdit Selection Restriction
  Rank FenceLookup RankProgram NativeRank TreeProgram Balance Bridge.
Set Implicit Arguments.
Fixpoint budget h := match h with 0 => 1 | S n => S (S (S (budget n))) end.

Definition charged h x y := budget h + (x+y).

Definition goodSplit t k left right cost :=
  balanced left /\ balanced right /\ order t=order left++order right /\
  nodes left=k /\ levels left<=levels t /\ levels right<=levels t /\
  cost<=charged (levels t) (levels left) (levels right).

Definition pathCost h := S ((h+(h+h))+(h+h)).
