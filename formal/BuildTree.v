(* Construction by the same integer halves and generator order as
   RankTree::buildRange. No balance or rank assumptions on an input tree. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations StringEditor Rank FenceLookup RankProgram
  NativeRank TreeProgram Balance Bridge Partitions.
Set Implicit Arguments.
Lemma half_next n : oneStep (Nat.div2 n) (Nat.div2 (S n)).
Proof.
  revert n. fix IH 1. intros [|[|n]];[now left|now right|].
  change (oneStep (S (Nat.div2 n)) (S (Nat.div2 (S n)))). destruct (IH n) as [H|H]; [left|right];now rewrite H.
Qed.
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
Lemma depth_next fuel : forall n, oneStep (depth fuel n) (depth fuel (S n)).
Proof.
  induction fuel as [|k IH];intros [|n];try now left.
  - right. destruct k;reflexivity.
  - change (oneStep (S (depth k (Nat.div2 (S n)))) (S (depth k (Nat.div2 (S (S n)))))).
    destruct (half_next (S n)) as [E|E];rewrite E;[now left|].
    destruct (IH (Nat.div2 (S n))) as [H|H];[left|right]; now rewrite H.
Qed.
Fixpoint stream (f:nat->bool) base n : list Item :=
  match n with 0 => [] | S count => (base,f base)::stream f (S base) count end.
Lemma stream_parts f a : forall base b,
  stream f base (a+S b) =
  stream f base a++(base+a,f (base+a))::stream f (S (base+a)) b.
Proof.
  induction a;intros base b;[now rewrite <-plus_n_O|].
  cbn [Nat.add stream app]. now rewrite IHa,<-plus_n_Sm.
Qed.

Lemma heights fuel left right :
  oneStep right left -> oneStep (depth fuel right) (depth fuel left).
Proof. intros [E|E];subst;[now left|apply depth_next]. Qed.
Theorem generated f fuel : forall base n, n<=fuel ->
  exists t, generate f fuel base n=Some t /\ balanced t /\
    nodes t=n /\ levels t=depth fuel n /\ order t=stream f base n.
Proof.
  induction fuel as [|k IH];intros base [|n] H.
  - exists Leaf. repeat split;reflexivity.
  - inversion H.
  - exists Leaf. repeat split;reflexivity.
  - apply le_S_n in H.
    destruct (parts n) as [L [R [D O]]].
    set (a:=Nat.div2 (S n)) in *. set (b:=S n-a-1) in *.
    destruct (IH base a (trans L H)) as [l [A [B [C [U W]]]]].
    destruct (IH (S (base+a)) b (trans R H)) as [r [E [F [G [V X]]]]].
    pose proof (heights k D) as J.
    exists (Node l (base+a) (f (base+a)) r).
    split.
    + cbn [generate]. fold a. fold b. now rewrite A,E.
    + split.
      * cbn [balanced]. split;[exact B|]. split;[exact F|].
        rewrite U,V. unfold adjacent,oneStep in *. intuition.
      * split;[rewrite size_step,C,G, O,<-plus_n_Sm; reflexivity|]. split.
        -- cbn [levels depth]. rewrite U,V,(max_reverse (step_low J)). reflexivity.
        -- cbn [order]. rewrite W,X. rewrite O. symmetry. apply stream_parts.
Qed.
Print Assumptions generated.
