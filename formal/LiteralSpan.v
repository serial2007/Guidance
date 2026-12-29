(* Authorization for a literal subrange. A map can be non-injective,
   sparse, out of order, or stale. Never trust sortedness, the two end
   values, or merely equal-looking neighbours. *)
From Corelib Require Import Lists.ListDef.
Require Import Kernel EditRender Operations Rendering StringEditor NativeEdit Damage
  Rank FenceLookup Balance Selection.
Set Implicit Arguments.

Definition Offsets := list (option nat).
Fixpoint readOffset (xs:Offsets) i :=
  match xs,i with [],_=>None | h::_,0=>h | _::rest,S n=>readOffset rest n end.
Definition atSource xs i source :=
  match readOffset xs i with Some k=>Nat.eqb k source | None=>false end.
Fixpoint scanOffsets xs i n source :=
  match n with 0=>true | S k=>
    andb (atSource xs i source) (scanOffsets xs (S i) k (S source)) end.
Definition aligned xs i n source :=
  forall j, j<n -> readOffset xs (i+j)=Some (source+j).
Lemma at_exact xs i n :
  atSource xs i n=true <-> readOffset xs i=Some n.
Proof.
  unfold atSource. destruct (readOffset xs i) as [k|];[|split;discriminate].
  split;[intro H;apply eqb_true in H;now subst|intro H;inversion H;apply self_equal].
Qed.
Theorem scan_iff xs n : forall i a, scanOffsets xs i n a=true <-> aligned xs i n a.
Proof.
  induction n as [|n IH];intros i a.
  - split;[intros _ j H;inversion H|reflexivity].
  - cbn [scanOffsets]. split.
    + intro H. apply andb_iff in H. destruct H as [O T].
      intros [|j] L.
      * rewrite <- !plus_n_O. now apply at_exact.
      * rewrite <- !plus_n_Sm. exact (proj1 (IH _ _) T _ (le_S_n _ _ L)).
    + intro H. apply andb_iff. split.
      * apply at_exact. specialize (H 0 (le_n_S _ _ (le_0_n n))). now rewrite <- !plus_n_O in H.
      * apply IH. intros j L. specialize (H (S j) (le_n_S _ _ L)).
        now rewrite <- !plus_n_Sm in H.
Qed.

(* An edit that owns the two neighbouring seams must have a witness
   from each existing neighbour too. An absent neighbour is permitted
   at the logical edge of a row, never in its interior. *)
Definition neighbours xs i n a :=
  andb (match i with
         | 0=>true
         | S prior=>match a with 0=>false | S offset=>atSource xs prior offset end end)
       (if Nat.ltb (i+n) (length xs) then atSource xs (i+n) (a+n) else true).
Definition literalRun (xs:Offsets) visible raw i n a strict :=
  andb (andb (Nat.eqb (length xs) visible) (permits 0 visible i n))
       (andb (permits 0 raw a n)
           (andb (scanOffsets xs i n a) (orb (negb strict) (neighbours xs i n a)))).
Theorem literal_iff xs visible raw i n a strict :
  literalRun xs visible raw i n a strict=true <->
  length xs=visible /\ i<=visible /\ n<=visible-i /\ a<=raw /\ n<=raw-a /\
  aligned xs i n a /\ (strict=true -> neighbours xs i n a=true).
Proof.
  unfold literalRun. split.
  - intro P. apply andb_iff in P. destruct P as [A B]. apply andb_iff in A,B.
    destruct A as [E V]. destruct B as [R D]. apply andb_iff in D.
    destruct D as [L H]. apply grant_inside in V,R. apply eqb_true in E.
    destruct V as [_ [X Y]]. destruct R as [_ [U W]].
    repeat split;try assumption;try (apply le_bool;assumption).
    + now apply scan_iff.
    + intros S. now subst strict.
  - intros [E [X [Y [U [W [L H]]]]]]. rewrite E,self_equal.
    unfold permits. rewrite (proj1 (le_bool _ _) X),(proj1 (le_bool _ _) Y),
        (proj1 (le_bool _ _) U),(proj1 (le_bool _ _) W),(proj2 (scan_iff _ _ _ _) L).
    destruct strict;[now rewrite (H eq_refl)|reflexivity].
Qed.
Theorem no_overflow xs visible raw i n a strict limit :
  visible<=limit -> raw<=limit -> literalRun xs visible raw i n a strict=true ->
  i+n<=limit /\ a+n<=limit.
Proof.
  intros V R K. apply literal_iff in K. destruct K as [_ [I [N [A [D _]]]]].
  split;[apply trans with visible|apply trans with raw]; try assumption;
    apply le_bool,add_within;apply le_bool;assumption.
Qed.
Print Assumptions literal_iff.
Print Assumptions no_overflow.
