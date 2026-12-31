(* Writer -> scanner -> exact source occurrence. The theorem is about
   the first syntactically eligible closer, not merely the last units of
   the serializer result. Include an arbitrary following fragment. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender SourceLex MathKernel MathProgram MathScope MathRepair
  FormulaWriterProgram LocationLoop DelimiterCuts.
Set Implicit Arguments.

(* The scanner's decision at a position depends on at most two units.
   Replace the suffix strictly after the entire closing delimiter. *)
Lemma append_after_close d m body : forall r t,
  closeAt d m (body++endToken d m++r)=Some (length body) ->
  closeAt d m (body++endToken d m++t)=Some (length body).
Proof.
  revert body. fix IH 1. intros [|x xs] r t.
  - clear IH. now destruct d,m.
  - pose proof (IH xs) as shorter. destruct xs as [|y ys].
    + clear shorter IH. destruct d,m;cbn [endToken app length];rewrite !MathScope.advance;
      cbn [peek]; destruct (closesMath _ _ x _);try discriminate;
      destruct (stopsInline _ x);try discriminate;
      destruct (quotesNext x _);try reflexivity;
      unfold bump; repeat match goal with |- context [closeAt ?a ?b ?s] =>
        destruct (closeAt a b s) end;discriminate.
    + cbn [app length]. rewrite !MathScope.advance. cbn [peek].
      destruct (closesMath d m x y);[discriminate|].
      destruct (stopsInline m x);[discriminate|].
      destruct (quotesNext x y).
      * destruct (closeAt d m (ys++endToken d m++r)) as [k|] eqn:C;[|discriminate].
        intro E. injection E as E. subst k. rewrite (IH ys r t C). reflexivity.
      * destruct (closeAt d m (y::ys++endToken d m++r)) as [k|] eqn:C;[|discriminate].
        intro E. injection E as E. subst k.
        pose proof (shorter r t C) as A. cbn [app] in A. rewrite A. reflexivity.
Qed.

Lemma exact_end d m s tail :
  atEnd d m s=true <-> First d m (s++endToken d m++tail) (length s).
Proof.
  unfold atEnd. split.
  - destruct (closeAt d m (s++endToken d m)) as [k|] eqn:C;[|discriminate].
    intro H. apply eqb_true in H. subst k. apply first_close.
    apply (@append_after_close d m s [] tail). now destruct d,m.
  - intro H. apply first_close in H.
    pose proof (@append_after_close d m s tail [] H) as A.
    assert (E:endToken d m++[]=endToken d m) by now destruct d,m.
    rewrite E in A. rewrite A. apply eq_refl_nat.
Qed.

Definition available m s :=
  usable true m s=true \/ atEnd false m s=true \/
  atEnd true m (pad s)=true \/ atEnd false m (pad s)=true.

(* No premise about which spelling the C++ writer chose. If no candidate
   works, its fallback is explicitly outside the success condition. *)
Theorem writer_domain m s :
  let '(d,p):=choose m s in
  (p=s \/ p=pad s) /\ (usable d m p=true <-> available m s).
Proof.
  unfold choose,available.
  destruct (usable true m s) eqn:D;[rewrite D;intuition|].
  destruct (atEnd false m s) eqn:S;[cbn [usable negb andb orb];intuition congruence|].
  destruct (atEnd true m (pad s)) eqn:P.
  - assert (U:usable true m (pad s)=true).
    { unfold usable. rewrite P. now destruct m. }
    rewrite U. intuition congruence.
  - destruct (atEnd false m (pad s)) eqn:F.
    + cbn [usable negb andb orb]. intuition congruence.
    + rewrite D. intuition congruence.
Qed.

Lemma pad_not_blank s : blank s=false -> blank (pad s)=false.
Proof.
  unfold pad. change (blank s=false -> blank (s++[32])=false).
  unfold blank,leftTrim. induction s as [|x xs IH];[discriminate|].
  cbn [app dropWhile]. destruct (white x);auto.
Qed.

Lemma opener_ok d m s tail :
  blank s=false -> usable d m s=true ->
  (d=true -> m=false -> peek (s++endToken d m++tail)<>36) /\
  atEnd d m s=true.
Proof.
  unfold usable. destruct d,m;cbn [negb orb andb];try solve [intuition discriminate].
  destruct s;[discriminate|]. cbn [app peek]. destruct (Nat.eqb n 36) eqn:E;
  [discriminate|]. split;[|assumption]. intros _ _ ->. discriminate.
Qed.

Theorem reparse d m p tail : blank p=false -> usable d m p=true ->
  mathWidthAt (candidate d m p++tail)=Some (length (candidate d m p)).
Proof.
  intros B U. destruct (@opener_ok d m p tail B U) as [O H].
  destruct (@opener_is_recognized d m (p++endToken d m++tail) O) as [A [D [L R]]].
  apply (proj1 (exact_end d m p tail)) in H. apply first_close in H.
  assert (K:Nat.eqb (peek (beginToken d m++p++endToken d m++tail)) 36=d) by now destruct d,m.
  unfold candidate,mathWidthAt. rewrite <- !app_assoc,A,D,K,L,drop_prefix,H,keep_prefix,B.
  rewrite !length_app,<-L,<-R. now destruct d,m.
Qed.

Theorem writer_occurrence m s tail pre (outer:Text) :
  blank s=false -> available m s ->
  let raw:=formulaText m s in
  mathWidthAt (raw++tail)=Some (length raw) /\
  complete (shift (length outer) (object (length pre) (length pre+length raw)))
           ((outer++pre)++raw++tail) (outer++pre) raw tail.
Proof.
  intros B A. pose proof (writer_domain m s) as H. unfold formulaText.
  destruct (choose m s) as [d p]. destruct H as [P [_ U]].
  split.
  - apply reparse;[destruct P as [->| ->];auto using pad_not_blank|auto].
  - apply translate_and_replace. now destruct d,m.
Qed.
Print Assumptions exact_end.
Print Assumptions writer_domain.
Print Assumptions writer_occurrence.

(* Recover both delimiters directly from the input at a candidate
   position. Neither mode nor opening width is supplied by the caller. *)
Lemma opening_units s :
  let a:=peek s in let b:=peek (skipn 1 s) in
  let d:=Nat.eqb a 36 in let m:=displayMath a b in
  openMath a b=true ->
  s=beginToken d m++skipn (mathWidth d m) s /\
  (d=true -> m=false -> b<>36).
Proof.
  destruct s as [|x xs];[discriminate|]. cbn [peek skipn].
  unfold openMath,displayMath.
  destruct (Nat.eqb x 36) eqn:X.
  - apply eqb_true in X. subst x. intro.
    destruct (Nat.eqb (peek xs) 36) eqn:Y.
    + destruct xs as [|y ys];[discriminate|]. cbn [peek] in Y.
      apply eqb_true in Y. subst y. split;[reflexivity|discriminate].
    + split;[reflexivity|]. intros _ _ P. rewrite P in Y. discriminate.
  - destruct (Nat.eqb x 92) eqn:Y;[|discriminate]. apply eqb_true in Y. subst x.
    destruct xs as [|y ys];[discriminate|]. cbn [peek].
    destruct (Nat.eqb y 40) eqn:K.
    + apply eqb_true in K. subst y. intro. split;[reflexivity|discriminate].
    + destruct (Nat.eqb y 91) eqn:T;[|discriminate].
      apply eqb_true in T. subst y. intro. split;[reflexivity|discriminate].
Qed.

Definition recognised s w d m payload rest :=
  s=candidate d m payload++rest /\ blank payload=false /\
  (d=true -> m=false -> peek payload<>36) /\
  First d m (payload++endToken d m++rest) (length payload) /\
  w=length (candidate d m payload).

Theorem source_exact s w :
  mathWidthAt s=Some w <->
  exists d m payload rest, recognised s w d m payload rest.
Proof.
  split.
  - unfold mathWidthAt.
    destruct (openMath (peek s) (peek (skipn 1 s))) eqn:O;[|discriminate].
    pose proof (opening_units s O) as [E N].
    set (d:=Nat.eqb (peek s) 36) in *.
    set (m:=displayMath (peek s) (peek (skipn 1 s))) in *.
    set (r:=skipn (mathWidth d m) s) in *.
    destruct (closeAt d m r) as [k|] eqn:C;[|discriminate].
    destruct (blank (firstn k r)) eqn:B;[discriminate|].
    intro W. injection W as W.
    destruct (exact_match d m r C) as [p [t [R [L _]]]].
    rewrite R,<-L,keep_prefix in B.
    exists d,m,p,t. unfold recognised,candidate.
    split;[rewrite <- !app_assoc;now rewrite <-R|].
    split;[exact B|]. split.
    + intros D M. specialize (N D M).
      rewrite E,R,D,M in N. destruct p;[discriminate|exact N].
    + split;[apply first_close;now rewrite <-R,L|].
      rewrite <-W,<-L,!length_app. now destruct d,m.
  - intros [d [m [p [r [E [B [N [F W]]]]]]]]. rewrite E,W.
    apply reparse;[exact B|]. unfold usable.
    apply (proj2 (exact_end d m p r)) in F. rewrite F.
    destruct d,m;try reflexivity. now rewrite (lit_false (N eq_refl eq_refl)).
Qed.

Theorem source_to_write s w tail pre (outer:Text) :
  mathWidthAt s=Some w ->
  exists d m p r,
    recognised s w d m p r /\
    complete (shift (length outer) (object (length pre) (length pre+w)))
      ((outer++pre)++s) (outer++pre) (candidate d m p) r /\
    mathWidthAt (formulaText m p++tail)=Some (length (formulaText m p)).
Proof.
  intro H. apply source_exact in H as [d [m [p [r E]]]].
  exists d,m,p,r. split;[exact E|].
  destruct E as [-> [B [N [F ->]]]]. split.
  - apply translate_and_replace. now destruct d,m.
  - assert (A:available m p).
    { apply (proj2 (exact_end d m p r)) in F.
      destruct d;[left|now right;left]. unfold usable. rewrite F.
      destruct m;[reflexivity|]. now rewrite (lit_false (N eq_refl eq_refl)). }
    exact (proj1 (@writer_occurrence m p tail pre outer B A)).
Qed.
Print Assumptions source_exact.
Print Assumptions source_to_write.
