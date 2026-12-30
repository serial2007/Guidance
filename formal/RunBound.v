(* A run is represented by its length. A transition consumes control
   exactly once. All later units in that same uninterrupted run belong
   to the destination as literal text. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Rendering StringEditor NativeEdit Selection
  Rank Balance Restriction FenceProgram FenceLexer CodeExit DelimiterProgram InputMethod.
Set Implicit Arguments.

Definition compact n : Marker := mark false n true.
Theorem counter_matches_raw m k :
  nativeCloses m (compact k)=hits m (copies (3+k) 96).
Proof. unfold hits. now rewrite marker_read. Qed.

Inductive Run := collecting (width:nat) | spent.
Definition accept m run :=
  match run with
  | spent=>(spent,false)
  | collecting k=>
    match release m k with
    | Fence=>(spent,true)
    | _=>(collecting (S k),false)
    end
  end.
Theorem one_tick m k :
  snd (accept m (collecting k))=true <->
  tilde m=false /\ 3+extra m<=S k.
Proof.
  pose proof (release_exact m k) as E. unfold accept.
  destruct (release m k);intuition discriminate.
Qed.
Fixpoint repeatKey m n run :=
  match n with
  | 0=>(run,0,0)
  | S rest=>
    let '(r,cmd):=accept m run in
    let '(final,commands,literals):=repeatKey m rest r in
    (final,if cmd then S commands else commands,if cmd then literals else S literals)
  end.
Theorem remains_literal m n : repeatKey m n spent=(spent,0,n).
Proof. induction n;[reflexivity|]. cbn [repeatKey accept]. now rewrite IHn. Qed.
Theorem at_most_one m n : forall run,
  let '(_,commands,literals):=repeatKey m n run in
  commands<=1 /\ commands+literals=n.
Proof.
  induction n as [|n IH];intros run;[cbn;auto|].
  cbn [repeatKey]. destruct (accept m run) as [r command] eqn:A.
  destruct command.
  - assert (E:r=spent).
    { destruct run as [k|];[|discriminate]. cbn [accept] in A.
      destruct (release m k); inversion A. reflexivity. }
    subst r. rewrite remains_literal. split;[constructor|reflexivity].
  - specialize (IH r). destruct (repeatKey m n r) as [[out c] l].
    destruct IH as [L E]. split;[exact L|now rewrite <-plus_n_Sm,E].
Qed.
Theorem finite_counter m k :
  tilde m=false -> k<3+extra m ->
  match fst (accept m (collecting k)) with
  | spent=>True | collecting next=>next<3+extra m end.
Proof.
  intro T. intro L. pose proof (one_tick m k) as A.
  unfold accept in *. destruct (release m k);try exact I;
    cbn in *;
    destruct (Nat.leb (3+extra m) (S k)) eqn:B.
  all: try solve [apply le_bool in B;destruct A as [_ H];discriminate (H (conj T B))].
  all: now apply exceeds in B.
Qed.
Print Assumptions counter_matches_raw.
Print Assumptions remains_literal.
Print Assumptions at_most_one.
Print Assumptions finite_counter.
