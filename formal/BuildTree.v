(* Construction by the same integer halves and generator order as
   RankTree::buildRange. No balance or rank assumptions on an input tree. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations StringEditor Rank FenceLookup RankProgram
  NativeRank TreeProgram Balance Bridge Partitions.
Set Implicit Arguments.

Lemma parts n : let a:=Nat.div2 (S n) in let b:=S n-a-1 in
  a<=n /\ b<=n /\ oneStep b a /\ S n=a+S b.
Proof.
  revert n. fix IH 1. intros [|[|n]]; [repeat split;[constructor|constructor|now left]|
     repeat split;[constructor|apply le_0_n|now right]|].
  set (x:=Nat.div2 (S n)).
  destruct (IH n) as [A [B [C E]]]. fold x in A,B,C,E.
  assert (Y:S (S n)-x-1=S (S n-x-1)).
  { clearbody x. clear -A. revert n A. induction x;intros [|n] A;[reflexivity|reflexivity|inversion A|].
    apply IHx. now apply le_S_n. }
  cbn zeta. change (S x<=S (S n) /\ S (S n)-x-1<=S (S n) /\
    oneStep (S (S n)-x-1) (S x) /\ S (S (S n))=S x+S (S (S n)-x-1)).
  rewrite Y. split;[auto using le_n_S,le_S|]. split;[auto using le_n_S,le_S|].
  split;[destruct C as [C|C];[left|right];f_equal;exact C|].
  cbn [Nat.add]. now rewrite <-plus_n_Sm,<-E.
Qed.
Fixpoint depth fuel n :=
  match fuel,n with 0,_ | _,0 => 0 | S k,S m => S (depth k (Nat.div2 (S m))) end.

Fixpoint stream (f:nat->bool) base n : list Item :=
  match n with 0 => [] | S count => (base,f base)::stream f (S base) count end.
