(* Unbounded delimiter words (comments, processing instructions, raw
   tags, stylesheet boundaries). A delimiter must occur in full, and
   there must be no earlier end or competing start in its scope. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender MathProgram MathScope InlineProgram SourceLex SourceMarkup
  ScopeProgram ScopeNative Operations StringEditor.
Open Scope md_scope.
Set Implicit Arguments.

Lemma prefix_exact word s :
  starts word s=true <-> exists rest, s=word++rest.
Proof.
  unfold starts. revert s. induction word as [|x xs IH];intro s.
  - split;[intro;now exists s|reflexivity].
  - destruct s as [|y ys];[split;[discriminate|intros [? E];discriminate]|].
    cbn [stripStart]. split.
    + destruct (Nat.eqb x y) eqn:E;[|discriminate]. apply eqb_true in E. subst y.
      intro H. apply IH in H as [rest ->]. now exists rest.
    + intros [rest E]. inversion E;subst. rewrite eq_refl_nat. apply IH. now exists rest.
Qed.

Section Words.
Variable stop : Text->bool.
Variable word : Text.
Fixpoint away (front after:Text) :=
  match front with
  | []=>True
  | x::xs=>starts word (front++after)=false /\ stop (front++after)=false /\ away xs after
  end.
Fixpoint search (s:Text) :=
  match s with
  | []=>None
  | _::tail=>if starts word s then Some 0 else
             if stop s then None else bump 1 (search tail)
  end.
Theorem first_word s n : word<>[] ->
  (search s=Some n <->
    exists before rest, s=before++word++rest /\ length before=n /\ away before (word++rest)).
Proof.
  intro W. split.
  - revert n. induction s as [|x s IH];intro n;[discriminate|].
    cbn [search]. destruct (starts word (x::s)) eqn:E.
    + intro H. injection H as H. subst n. apply prefix_exact in E as [rest A].
      exists [],rest. repeat split;auto.
    + destruct (stop (x::s)) eqn:S;[discriminate|].
      destruct (search s) as [k|] eqn:C;[|discriminate].
      intro H. injection H as H. subst n. destruct (IH k eq_refl) as [b [r [-> [L P]]]].
      exists (x::b),r. cbn [away app length]. rewrite L. repeat split;auto.
  - intros [b [r [-> [<- H]]]]. induction b as [|x b IH].
    + cbn [app length]. assert (A: starts word (word++r)=true) by
        (apply prefix_exact;now exists r).
      generalize A. destruct (word++r) eqn:E.
      * destruct word;[contradiction|discriminate].
      * intro K. cbn [search]. now rewrite K.
    + destruct H as [E [S P]]. cbn [app] in E,S. cbn [app search length].
      rewrite E,S,(IH P). reflexivity.
Qed.
End Words.

Theorem raw_location opening ending s n : ending<>[] ->
  (rawEnd opening ending s=Some n <->
   exists front rest, s=front++ending++rest /\ length front=n /\
   away (rawPrefix opening) ending front (ending++rest)).
Proof.
  intro N. assert (E:rawEnd opening ending s=search (rawPrefix opening) ending s)
    by (induction s;[reflexivity|];cbn [rawEnd search];now rewrite IHs).
  rewrite E. now apply first_word.
Qed.
Theorem literal_location ending s n : ending<>[] ->
  (findText ending s=Some n <->
   exists front rest, s=front++ending++rest /\ length front=n /\
   away (fun _=>false) ending front (ending++rest)).
Proof.
  intro N. assert (E:findText ending s=search (fun _=>false) ending s)
    by (induction s;[reflexivity|];cbn [findText search];now rewrite IHs).
  rewrite E. now apply first_word.
Qed.

(* The source lexer counts the spaces before '>' in a CSS closing
   tag. They are part of the token even when they include line breaks. *)
Lemma separate_spaces s : s=prefixWhile white s++leftTrim s.
Proof.
  unfold prefixWhile,leftTrim. induction s as [|x xs IH];[reflexivity|].
  cbn [dropWhile length]. destruct (white x).
  - assert (K:S (length xs)-length (dropWhile white xs)=S (length xs-length (dropWhile white xs))).
    { assert (F:forall (a b c:Text), a=b++c -> S (length a)-length c=S (length a-length c)).
      { intros a b c ->. rewrite length_app,comm,plus_n_Sm,!sub_plus. reflexivity. }
      eapply F. exact IH. }
    rewrite K. cbn [firstn app]. now rewrite <-IH.
  - cbn [length]. assert (E:forall n,n-n=0) by (induction n;auto).
    rewrite E. reflexivity.
Qed.
Definition eligible st := match st with Plain _ 0 | Slash _ | Failed=>true | _=>false end.
Definition ending st s := andb (eligible st)
  (andb (starts "</style" s) (headIs (Nat.eqb 62) (leftTrim (skipn 7 s)))).
Definition restart st s := andb (eligible st) (rawPrefix "<style" s).
Inductive Sheet : CssState -> Text -> nat -> nat -> Prop :=
| Found st s : ending st s=true ->
  Sheet st s 0 (8+length (prefixWhile white (skipn 7 s)))
| Later st u s n k : ending st (u::s)=false -> restart st (u::s)=false ->
  Sheet (cssNext st u) s n k -> Sheet st (u::s) (S n) k.

Theorem sheet_location st s n k :
  sheetEnd st s=Some (n,k) <-> Sheet st s n k.
Proof.
  split.
  - revert st n k. induction s as [|x s IH];intros st n k;[discriminate|].
    cbn [sheetEnd]. fold (eligible st). fold (ending st (x::s)). fold (restart st (x::s)).
    destruct (ending st (x::s)) eqn:E.
    + intro H. injection H as H K. subst. now constructor.
    + destruct (restart st (x::s)) eqn:R;[discriminate|].
      destruct (sheetEnd _ _) as [[a b]|] eqn:P;[|discriminate].
      intro H. injection H as H K. subst. econstructor;eauto.
  - intro H. induction H as [st s E|st x s a b E R P IH].
    + destruct s;[unfold ending in E;destruct (eligible st);discriminate|]. cbn [sheetEnd]. unfold ending,eligible in E. now rewrite E.
    + cbn [sheetEnd]. unfold ending,eligible in E. unfold restart,eligible in R. now rewrite E,R,IH.
Qed.

Theorem sheet_spelling st s n k :
  sheetEnd st s=Some (n,k) ->
  exists front spaces tail, s=front++rawASCII "</style"++spaces++62::tail /\
    length front=n /\ k=8+length spaces /\ leftTrim (spaces++62::tail)=62::tail.
Proof.
  intro H. apply sheet_location in H. induction H as [st s E|st x s a b E R P IH].
  - unfold ending in E. destruct (eligible st);[|discriminate].
    destruct (starts "</style" s) eqn:A;[|discriminate]. apply prefix_exact in A as [t ->].
    change (headIs (Nat.eqb 62) (leftTrim t)=true) in E.
    pose proof (separate_spaces t) as B. destruct (leftTrim t) as [|ch tail] eqn:C;[discriminate|].
    cbn [headIs] in E. apply eqb_true in E. subst ch.
    exists [],(prefixWhile white t),tail. rewrite <-B. auto.
  - destruct IH as [p [ws [t [-> [L Q]]]]]. exists (x::p),ws,t.
    cbn [app length]. rewrite L. auto.
Qed.
Print Assumptions raw_location.
Print Assumptions literal_location.
Print Assumptions sheet_location.
Print Assumptions sheet_spelling.
