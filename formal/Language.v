(* A language dialog is an edit of a lexical field. The changed word,
   its original spelling and the two protected parts are all derived
   from the actual header string, with no patch supplied by the caller. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations StringEditor Rendering NativeEdit
               FenceProgram FenceLexer.
Set Implicit Arguments.
Definition stops (p:nat->bool) (s:Text) :=
  match s with []=>True | x::_=>p x=false end.
Lemma taken p s : let '(a,z):=takeWhile p s in
  s=a++z /\ stops p z /\
  (forall r,stops p r -> takeWhile p (a++r)=(a,r)).
Proof.
  induction s as [|x xs IH].
  - split;[reflexivity|]. split;[constructor|].
    intros [|x xs] H;[reflexivity|]. cbn [takeWhile app]. now rewrite H.
  - cbn [takeWhile]. destruct (p x) eqn:T.
    + destruct (takeWhile p xs) as [a z]. destruct IH as [A [B C]].
      split;[now rewrite A|]. split;[assumption|].
      intros r H. cbn [takeWhile app]. now rewrite T,C.
    + split;[reflexivity|]. split;[exact T|].
      intros [|y ys] H;[reflexivity|]. cbn [takeWhile app]. now rewrite H.
Qed.
Definition content x:=negb (blankUnit x).
Lemma is_word s suffix :
  safe s=true -> stops content suffix -> takeWhile content (s++suffix)=(s,suffix).
Proof.
  induction s as [|x xs IH];intros H K.
  - destruct suffix;[reflexivity|]. cbn [takeWhile app]. now rewrite K.
  - cbn [safe] in H. destruct (reserved x) eqn:R;[discriminate|].
    assert (C:content x=true).
    { unfold content,blankUnit. destruct (Nat.eqb x 32) eqn:A,(Nat.eqb x 9) eqn:B;
      try (apply eqb_true in A;subst;discriminate);
      try (apply eqb_true in B;subst;discriminate);reflexivity. }
    cbn [app takeWhile]. now rewrite C,IH.
Qed.
Lemma leading_word s suffix : safe s=true -> s<>[] -> stops blankUnit (s++suffix).
Proof.
  intros H K. destruct s as [|x xs];[contradiction|].

  change (blankUnit x=false). cbn [safe] in H.
  unfold blankUnit. destruct (Nat.eqb x 32) eqn:A,(Nat.eqb x 9) eqn:B;
  try (apply eqb_true in A;subst;discriminate);
  try (apply eqb_true in B;subst;discriminate);reflexivity.
Qed.
Definition editInfo info value :=
  let '(lhs,_,rhs,more):=field info in lhs++spellLabel more value++rhs.
Theorem preserved info value :
  let '(lhs,x,rhs,more):=field info in
  info=lhs++x++rhs /\
  splice info (length lhs) (length x) (spellLabel more value)=editInfo info value /\
  splice (editInfo info value) (length lhs) (length (spellLabel more value)) x=info.
Proof.
  unfold editInfo,field. fold content.
  pose proof (taken blankUnit info) as P.
  destruct (takeWhile blankUnit info) as [l rest]. destruct P as [A _].
  pose proof (taken content rest) as Q.
  destruct (takeWhile content rest) as [x r]. destruct Q as [B _].
  rewrite A,B,!write_exact. now split.
Qed.

Lemma token_empty lang : token lang=[] -> lang=[].
Proof.
  intro H. pose proof (proj1 (any_language lang)) as I. rewrite H in I. now symmetry.
Qed.
Lemma whitespace_suffix s :
  nonempty (snd (takeWhile blankUnit s))=false -> takeWhile blankUnit s=(s,[]).
Proof.
  pose proof (taken blankUnit s) as H.
  destruct (takeWhile blankUnit s) as [a [|x rest]];[|discriminate].
  destruct H as [A _]. assert (Z:forall v:Text,v++[]=v) by (induction v;cbn;congruence).
  rewrite Z in A. now subst.
Qed.
(* A blank label before extra attributes is represented by one encoded
   space, so the first attribute can never become the new language. *)
Definition label (s:Text) :=
  let '(_,word,_,_):=field s in
  let decoded:=unquote word in
  if nonempty (snd (takeWhile blankUnit decoded)) then decoded else [].
Theorem roundtrip info v :
  label (editInfo info v) =
    if nonempty (snd (takeWhile blankUnit v)) then v else [].
Proof.
  unfold editInfo,field. fold content.
  pose proof (taken blankUnit info) as P.
  destruct (takeWhile blankUnit info) as [l rest]. destruct P as [_ [_ P]].
  pose proof (taken content rest) as Q.
  destruct (takeWhile content rest) as [x r]. destruct Q as [_ [K _]].
  assert (W:forall word,word<>[] ->
    label (l++token word++r) =
    if nonempty (snd (takeWhile blankUnit word)) then word else []).
  { intros word M. destruct (any_language word) as [I J].
    assert (T: token word<>[]) by (intro E; apply M; now apply token_empty).
    unfold label,field. fold content.
    rewrite (P _ (@leading_word _ _ J T)),(@is_word _ _ J K),I. reflexivity. }
  unfold spellLabel. destruct v as [|a b].
  - destruct (nonempty (snd (takeWhile blankUnit r))) eqn:E.
    + change (label (l++token [32]++r)=[]). rewrite W by discriminate. reflexivity.
    + assert (Z:takeWhile blankUnit r=(r,[])) by (now apply whitespace_suffix).
      assert (L:forall w,takeWhile blankUnit w=(w,[]) ->
                 takeWhile blankUnit (l++w)=(l++w,[])).
      { intros w H.
        assert (G:takeWhile blankUnit (l++[])=(l,[])) by (apply P;constructor).
        revert G. clear P W. induction l as [|a b IH];[exact (fun _=>H)|].
        cbn [app takeWhile]. destruct (blankUnit a);[|discriminate].
        destruct (takeWhile blankUnit (b++[])) as [u z].
        intro EQ. injection EQ as EQ1 EQ2. subst u z. now rewrite (IH eq_refl). }
      change (label (l++r)=[]). unfold label,field. now rewrite L.
  - apply W. discriminate.
Qed.
Print Assumptions preserved.
Print Assumptions roundtrip.
