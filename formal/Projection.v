(* The origin and the source pane can spell the same text differently.
   A logical edit strictly inside an unchanged run uses neither neighbour.
   The calculated position is in the original, not the displayed string. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Native Kernel Operations Rendering StringEditor NativeEdit
  Selection Restriction Rank Balance Bridge NativeRank Reload Pieces Lineage Projected.
Set Implicit Arguments.

Lemma cutoff a b n k xs x y i :
  x+i<=a ->
  locate (Some (a,b,n,k)::xs) x y (x+i) false =
    Some (Some (a,b,n,k)::xs,x,y,y+i).
Proof.
  intros H. cbn [locate]. rewrite sub_plus.
  destruct (Nat.ltb (x+i) a) eqn:X;[reflexivity|].
  apply less_true,le_bool in X. rewrite (both_way X H),self_equal. reflexivity.
Qed.
Lemma end_reached a b n k rest x y pos :
  a+n<=pos ->
  locate (Some (a,b,n,k)::rest) x y pos true=locate rest (a+n) (b+k) pos true.
Proof.
  intro E. cbn [locate]. pose proof (trans (plus_left a n) E) as K.
  rewrite (less_false _ _ (proj1 (le_bool _ _) K)).
  rewrite (less_false _ _ (suffix_fits _ _ _ (proj1 (le_bool _ _) E))).
  destruct (Nat.eqb a pos) eqn:P;[|reflexivity].
  apply eqb_true in P. subst pos.
  assert (Q:n=0).
  { pose proof (suffix_fits _ _ _ (proj1 (le_bool _ _) E)) as X.
    assert (B:a-a=0) by (clear;induction a;cbn;auto).
    rewrite B in X. destruct n;[reflexivity|discriminate]. }
  rewrite Q. reflexivity.
Qed.

Theorem translated_window p i j n :
  retained p i j n -> 0<n ->
  forall x y, exists rest a b,
    window (instructions x y p) x y (x+i) n true=Some (rest,a,b,y+j,n).
Proof.
  intros T N. induction T as [t i w K|keep old value p i w K|k old value p i j w T IH];intros x y.
  - unfold window. cbn [instructions locate]. destruct w;[inversion N|].
    rewrite sub_plus,<-assoc,sub_plus,assoc,not_beyond_start,sub_plus.
    repeat eexists.
  - assert (B:x+i<x+length keep).
    { destruct w as [|w];[inversion N|]. rewrite <-plus_n_Sm in K.
      exact (not_reached (le_n x) (trans (le_n_S _ _ (plus_left _ _)) K)). }
    unfold window. cbn [instructions].
    set (a:=x+length keep). set (b:=y+length keep).
    set (tail:=instructions _ _ p).
    assert (H:locate (Some (a,b,length old,length value)::tail) x y (x+i) true=
                 Some (Some (a,b,length old,length value)::tail,x,y,y+i)).
    { assert (Z:Nat.ltb (x+i) a=true) by now apply le_bool. cbn [locate]. rewrite Z,sub_plus. reflexivity. }
    rewrite H,<-assoc.
    rewrite (@cutoff a b _ _ _ x y (i+w) (plus_both (le_n x) K)).
    rewrite assoc,not_beyond_start,sub_plus. destruct w;[inversion N|]. repeat eexists.
  - cbn [instructions]. rewrite !assoc. unfold window.
    rewrite end_reached;[exact (IH N _ _)|apply plus_left].
Qed.

Lemma mapped_span p i j w :
  retained p i j w -> i+w<=length (before p) /\ j+w<=length (after p).
Proof.
  intro R. induction R.
  - now split.
  - cbn [before after]. rewrite !length_app. split; eapply trans;[eassumption|apply plus_left|eassumption|apply plus_left].
  - cbn [before after]. rewrite !length_app,<- !assoc. destruct IHR.
    split;repeat apply plus_both;auto using le_n.
Qed.

(* The resulting bytes keep the authoritative prefix and suffix, even if
   their displayed spelling is different in length. No selected example
   or grammar of inline tags is needed to locate either endpoint. *)
Theorem projection_splice p i j n value :
  retained p i j n -> 0<n ->
  seam (after p) j=true -> seam (after p) (j+n)=true ->
  let target:=splice (before p) i n value in
  projected (after p) target (length (before p))
    [Some (i,i,n,length value)] (instructions 0 0 p) 0 0 (Some (0,[])) =
  Some (splice (after p) j n value).
Proof.
  intros R P L H. cbn zeta. destruct (mapped_span R) as [A B].
  assert (X:i<length (before p)).
  { destruct n as [|n];[inversion P|].
    rewrite <-plus_n_Sm in A. exact (trans (le_n_S _ _ (plus_left _ _)) A). }
  assert (Y:Nat.eqb i (length (before p))=false).
  { destruct (Nat.eqb _ _) eqn:E;[|reflexivity]. apply eqb_true in E.
    rewrite E in X. exact (False_rect _ (no_cycle X)). }
  destruct (@translated_window p i j n R P 0 0) as [ds [a [b W]]].
  cbn [Nat.add] in W. cbn [projected]. rewrite Y. cbn [negb]. rewrite W.
  assert (Z:permits 0 (length (after p)) j n=true).
  { unfold permits. rewrite (proj1 (le_bool _ _) (trans (plus_left _ _) B)).
    exact (suffix_fits _ _ _ (proj1 (le_bool _ _) B)). }
  assert (M:selected (splice (before p) i n value) i (length value)=value).
  { unfold splice. pose proof (copy_exact (firstn i (before p)) value (skipn (i+n) (before p))) as K.
    rewrite (keep_length _ _ (proj1 (le_bool _ _) (trans (plus_left _ _) A))) in K. exact K. }
  unfold nativeReplace. rewrite Z,L,H,M. cbn [negb nativeCommit skipn app].
  replace (j-0) with j by (destruct j;reflexivity). now rewrite <-app_assoc.
Qed.
Print Assumptions translated_window.
Print Assumptions projection_splice.

Lemma later_boundary a b n k rest x y pos :
  a+n<=pos -> a<pos ->
  locate (Some (a,b,n,k)::rest) x y pos false=locate rest (a+n) (b+k) pos false.
Proof.
  intros A B. cbn [locate].
  assert (K:Nat.eqb a pos=false).
  { destruct (Nat.eqb _ _) eqn:H;[|reflexivity].
    apply eqb_true in H. subst a. exact (False_rect _ (no_cycle B)). }
  rewrite K,(less_false _ _ (proj1 (le_bool _ _) (trans (plus_left _ _) A))),
       (less_false _ _ (suffix_fits _ _ _ (proj1 (le_bool _ _) A))). reflexivity.
Qed.
Lemma past_right p i j n : retained p i j n -> 0<n ->
  forall x y, exists rest a b,
    locate (instructions x y p) x y (x+(i+n)) false=Some (rest,a,b,y+(j+n)).
Proof.
  intros T N. induction T as [t i w K|keep old value p i w K|k old value p i j w T IH];intros x y.
  - cbn [instructions locate]. rewrite sub_plus. repeat eexists.
  - cbn [instructions]. eexists. eexists. eexists.
    apply cutoff. exact (plus_both (le_n x) K).
  - cbn [instructions]. rewrite <- (assoc _ i w),<- (assoc _ j w).
    rewrite (assoc x _ (i+w)),(assoc y _ (j+w)),(assoc x (length k) _),(assoc y (length k) _).
    rewrite later_boundary;[exact (IH N _ _)|apply plus_left|].
    rewrite <-assoc. destruct w;[inversion N|].
    rewrite <- !plus_n_Sm. apply le_n_S,plus_left.
Qed.
Theorem insertion_before p i j n :
  retained p i j n -> 0<n ->
  exists tail a b,
    window (instructions 0 0 p) 0 0 i 0 (negb (Nat.eqb i (length (before p))))=
      Some (tail,a,b,j,0).
Proof.
  intros T N. pose proof (proj1 (mapped_span T)) as K.
  destruct (@translated_window p i j n T N 0 0) as [out [x [y H]]].
  assert (D: Nat.eqb i (length (before p))=false).
  { destruct (Nat.eqb _ _) eqn:E;[|reflexivity]. apply eqb_true in E.
    rewrite <-E in K. destruct n; [inversion N|].
    rewrite <-plus_n_Sm in K. exact (False_rect _ (no_cycle (trans (le_n_S _ _ (plus_left _ _)) K))). }
  rewrite D. cbn [Nat.add] in H. unfold window in *.
  cbn [negb]. destruct (locate _ _ _ i true) as [[[[ds a] b] pos]|];[|discriminate].
  destruct n;[inversion N|]. cbn [Nat.eqb] in H.
  destruct (locate _ _ _ _ false) as [[[[more m] k] end_]|];[|discriminate].
  destruct (Nat.ltb _ _);[discriminate|]. inversion H. repeat eexists.
Qed.
Theorem insertion_at_end p i j n :
  retained p i j n -> 0<n -> i+n=length (before p) ->
  exists tail a b, window (instructions 0 0 p) 0 0 (i+n) 0
    (negb (Nat.eqb (i+n) (length (before p))))=Some (tail,a,b,j+n,0).
Proof.
  intros T N E. destruct (@past_right p i j n T N 0 0) as [ds [a [b H]]].
  cbn [Nat.add] in H. unfold window. rewrite <-E,self_equal. cbn [negb].
  rewrite H. repeat eexists.
Qed.
Print Assumptions insertion_before.
Print Assumptions insertion_at_end.
