(* Relate row cuts to complete spellings. In particular searching from a
   display's FIRST LF for the next textual closer is not an admissible
   implementation. A quoted closer can lie anywhere in the payload. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations StringEditor Rank MathProgram MathScope
  SourceLex RawLocations FormulaWriterProgram FormulaLocation DelimiterLocation.
Set Implicit Arguments.

Definition lineStop base s :=
  match findText [LF] s with
  | Some n=>base+n
  | None=>base+length s end.
Definition displayEntry base raw :=
  match findText [LF] raw with
  | None=>None
  | Some n=>Some (base+n,base+length raw) end.

Lemma lf_head u s : starts [LF] (u::s)=Nat.eqb LF u.
Proof.
  unfold starts. cbn [InlineProgram.stripStart]. destruct (Nat.eqb LF u);reflexivity.
Qed.
Fixpoint singleRow (s:Text) :=
  match s with []=>True | u::us=>u<>LF /\ singleRow us end.
Lemma missing_lf s : findText [LF] s=None <-> singleRow s.
Proof.
  induction s as [|u s IH];[now split|].
  cbn [findText singleRow]. rewrite lf_head. destruct (Nat.eqb LF u) eqn:E.
  - apply eqb_true in E. subst u. split;[discriminate|intros [H _];congruence].
  - split.
    + intro H. split;[intro A;subst;discriminate|]. apply IH.
      now destruct (findText [LF] s).
    + intros [_ R]. apply IH in R. now rewrite R.
Qed.
Lemma first_lf s n : findText [LF] s=Some n ->
  exists before rest, s=before++LF::rest /\ singleRow before /\ n=length before.
Proof.
  revert n. induction s as [|u s IH];intro n;[discriminate|].
  cbn [findText]. rewrite lf_head. destruct (Nat.eqb LF u) eqn:E.
  - apply eqb_true in E. subst u. intro H. injection H as H. subst n.
    exists [],s. repeat split.
  - destruct (findText [LF] s) as [k|] eqn:R;[|discriminate].
    intro H. injection H as H. subst n. destruct (IH k eq_refl) as [b [t [-> [B ->]]]].
    exists (u::b),t. cbn [app singleRow length]. repeat split;auto. intro A. subst. discriminate.
Qed.
Lemma next_row s base :
  exists kept rest, s=kept++rest /\ singleRow kept /\
    (rest=[] \/ exists t,rest=LF::t) /\ lineStop base s=base+length kept.
Proof.
  unfold lineStop. destruct (findText [LF] s) as [n|] eqn:E.
  - apply first_lf in E as [b [r [-> [B ->]]]]. exists b,(LF::r). eauto 7.
  - exists s,[]. apply missing_lf in E. split;[|auto].
    clear. induction s;cbn;congruence.
Qed.

Theorem display_binding s w base key past :
  mathWidthAt s=Some w ->
  displayEntry base (firstn w s)=Some (key,past) ->
  exists leading rest continuation next,
    s=leading++LF::rest++continuation++next /\ singleRow leading /\
    key=base+length leading /\ past=base+w /\ key<past /\
    singleRow continuation /\ (next=[] \/ exists t,next=LF::t) /\
    lineStop past (skipn w s)=base+w+length continuation.
Proof.
  intros H E. apply source_exact in H as [d [m [p [r [-> [_ [_ [_ ->]]]]]]]].
  rewrite keep_prefix in E. rewrite drop_prefix.
  unfold displayEntry in E. destruct (findText _ _) as [n|] eqn:F;[|discriminate].
  injection E as E K. subst key past.
  destruct (next_row r (base+length (candidate d m p))) as [c [t [R A]]].
  apply first_lf in F as [b [q [G [B ->]]]].
  exists b,q,c,t. split;[rewrite G,R,<-app_assoc;reflexivity|].
  split;[exact B|]. split;[reflexivity|]. split;[reflexivity|]. split;[|exact A].
  rewrite G,length_app. cbn [length]. rewrite succ,succ. apply le_n_S.
  rewrite assoc. apply plus_left.
Qed.

(* Invert the native field pass. An actual first pipe is either the
   first unquoted separator or there is only a terminal field at EOF.
   This direction does not require an already partitioned list of cells. *)
Theorem pipe_or_end s : forall base start i hit later,
  rawFields base start i s=hit::later ->
  MathProgram.first hit=base+start /\
  ((stop hit=base+(length s+i) /\ later=[]) \/
   exists front tail, s=front++124::tail /\ Interior front /\
     stop hit=base+(length front+i) /\
     later=rawFields base (S (length front+i)) (S (length front+i)) tail).
Proof.
  revert s. fix IH 1. intros [|x xs] base start i hit later.
  - cbn [rawFields]. destruct (Nat.ltb start i);[|discriminate].
    clear IH. intro H. inversion H. auto.
  - pose proof (IH xs) as smaller. cbn [rawFields].
    destruct (Nat.eqb x 92) eqn:Q.
    + apply eqb_true in Q. subst x. destruct xs as [|y ys];clear smaller.
      * clear IH. intro H. inversion H. auto.
      * intro H. apply (IH ys) in H as [A [[B C]|[f [t [E [P [B C]]]]]]];split;try exact A.
        -- clear IH. left. cbn [length]. rewrite !(succ (length ys)) in B. auto.
        -- clear IH. right. exists (92::y::f),t. rewrite E. cbn [length app].
           rewrite !(succ (length f)) in B,C. repeat split;auto using QuoteField.
    + clear IH. destruct (Nat.eqb x 124) eqn:D.
      * apply eqb_true in D. subst x. intro H. inversion H;subst. split;[reflexivity|].
        right. exists [],xs. repeat split. constructor.
      * intro H. apply smaller in H as [A [[B C]|[f [t [E [P [B C]]]]]]];split;try exact A.
        -- left. cbn [length]. rewrite succ in B. auto.
        -- right. exists (x::f),t. rewrite E. cbn [length app]. rewrite succ in B,C.
           repeat split;auto. apply UnitField;[intro;subst;discriminate|intro;subst;discriminate|exact P].
Qed.
Print Assumptions display_binding.
Print Assumptions pipe_or_end.
