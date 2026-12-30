(* The native scanner consumes one line at a time. The reference lexer
   uses a structural split after at most three spaces. The two programs
   must agree on the kind, the full run length and the entire tail. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering Kernel NativeEdit FenceProgram.
Set Implicit Arguments.

Lemma run_exact ch s : countRun ch s=markerTail ch s.
Proof.
  induction s as [|x xs IH];[reflexivity|].
  cbn [countRun markerTail]. rewrite IH.
  assert (E:Nat.eqb x ch=Nat.eqb ch x).
  { destruct (Nat.eqb x ch) eqn:L, (Nat.eqb ch x) eqn:R;try reflexivity;
      [apply eqb_true in L|apply eqb_true in R]; subst;now rewrite self_equal in *. }
  now rewrite E.
Qed.
Lemma padding_exact s : endPad s=padding s.
Proof.
  induction s as [|x xs IH];[reflexivity|].
  cbn [endPad padding]. rewrite IH. now destruct (orb _ _).
Qed.
Lemma tick_exact s : containsTick s=tickIn s.
Proof.
  induction s as [|x xs IH];[reflexivity|].
  cbn [containsTick tickIn]. rewrite IH. now destruct (Nat.eqb x 96).
Qed.
Lemma overindent fuel s :
  indent (S fuel) s=None -> exists xs,spaces fuel s=32::xs.
Proof.
  revert s. induction fuel as [|k IH];intros [|x s] H;try discriminate;
    cbn [indent] in H;destruct (Nat.eqb x 32) eqn:E;try discriminate.
  - apply eqb_true in E. subst. exists s. reflexivity.
  - cbn [spaces]. rewrite E. now apply IH.
Qed.
Lemma valid_indent fuel s v :
  indent (S fuel) s=Some v -> spaces fuel s=v.
Proof.
  revert s. induction fuel as [|k IH];intros [|x s] H;
    cbn [indent] in H;try (injection H as H;exact H);
    destruct (Nat.eqb x 32) eqn:E;try discriminate.
  - now injection H.
  - cbn [spaces]. rewrite E. now apply IH.
  - cbn [spaces]. rewrite E. now injection H.
Qed.
Theorem read_exact s : nativeRow s=boundary s.
Proof.
  unfold nativeRow,boundary. destruct (indent 4 s) as [v|] eqn:H.
  2: { destruct (@overindent 3 s H) as [xs L]. rewrite L. reflexivity. }
  rewrite (@valid_indent 3 s v H).
  destruct v as [|ch [|x [|y tail]]];try reflexivity.
  - now destruct (orb _ _).
  - destruct (orb _ _);[|reflexivity]. cbn [markerTail]. now destruct (Nat.eqb ch x).
  - unfold classifyRun. rewrite run_exact.
    destruct (markerTail ch _) as [n info]. rewrite padding_exact,tick_exact.
    destruct (Nat.eqb ch 96) eqn:T, (Nat.eqb ch 126) eqn:W.
    + apply eqb_true in T,W. congruence.
    + destruct n as [|[|n]];try reflexivity. cbn [andb negb orb Nat.ltb Nat.leb].
      assert (K:S(S n)-2=n) by (destruct n;reflexivity). now rewrite K.
    + destruct n as [|[|n]];try reflexivity.
      assert (K:S(S n)-2=n) by (destruct n;reflexivity). now rewrite K.
    + reflexivity.
Qed.
Theorem physical_read s : readFence s=boundary (rowText s).
Proof. apply read_exact. Qed.
Theorem close_exact m t : nativeCloses m t=EditRender.closes m t.
Proof. unfold nativeCloses. rewrite <-close_equivalence. reflexivity. Qed.
Print Assumptions physical_read.
Print Assumptions close_exact.

(* A reference decoder for the emitted language alphabet. The decimal
   values are computed from the digits, not read back from the encoder.
   The engine sees one single token including any encoded whitespace. *)
Fixpoint unquote (s:Text) : Text :=
  match s with
  | []=>[]
  | c::xs=>
    if Nat.eqb c 38 then
      match xs with
      | 35::h::t::u::59::rest => ((h-48)*100+(t-48)*10+(u-48))::unquote rest
      | _=>c::unquote xs
      end
    else c::unquote xs
  end.
Definition reserved (n:nat) :=
  match n with
  | 9 | 10 | 13 | 32 | 34 | 36 | 60 | 62 | 92 | 96 | 124 | 126 => true
  | _=>false
  end.
Fixpoint safe (s:Text) :=
  match s with []=>true | x::xs=>if reserved x then false else safe xs end.
(* Exhaust the ASCII decision tree once. The open final branch contains
   every remaining code unit, including both halves of a surrogate pair. *)
Lemma unit_inverse x rest :
  unquote (quoteUnit x ++ rest)=x :: unquote rest.
Proof. do 127 (destruct x as [|x];[reflexivity|]). reflexivity. Qed.
Lemma unit_safe x rest : safe (quoteUnit x++rest)=safe rest.
Proof. do 127 (destruct x as [|x];[reflexivity|]). reflexivity. Qed.
Theorem any_language language :
  unquote (token language)=language /\ safe (token language)=true.
Proof.
  induction language as [|x xs [H S]];[now split|].
  unfold token in *. cbn [flat_map]. now rewrite unit_inverse,unit_safe,H,S.
Qed.
Lemma reserved_safe s : safe s=true -> tickIn s=false.
Proof.
  induction s as [|x xs IH];[reflexivity|].
  cbn [safe tickIn]. destruct (reserved x) eqn:R;[discriminate|].
  destruct (Nat.eqb x 96) eqn:T;[apply eqb_true in T;subst;discriminate|].
  exact IH.
Qed.
Print Assumptions any_language.

Definition symbol (wave:bool) := if wave then 126 else 96.
Fixpoint copies n x : Text :=
  match n with 0=>[] | S k=>x::copies k x end.
Definition delimiter wave width := copies (3+width) (symbol wave).
Lemma unpadded info x : safe (x::info)=true ->
  reserved x=false /\ padding (x::info)=false.
Proof.
  cbn [safe]. destruct (reserved x) eqn:R;[discriminate|]. intro H.
  split;[reflexivity|]. cbn [padding].
  destruct (Nat.eqb x 32) eqn:P,(Nat.eqb x 9) eqn:Q;
    try (apply eqb_true in P;subst;discriminate);
    try (apply eqb_true in Q;subst;discriminate);reflexivity.
Qed.
Lemma run_end wave info n : safe info=true ->
  markerTail (symbol wave) (copies n (symbol wave)++info)=(n,info).
Proof.
  intro H. induction n as [|n IH].
  - destruct info as [|x xs];[reflexivity|]. cbn [copies app markerTail].
    destruct (Nat.eqb _ _) eqn:E;[|reflexivity].
    apply eqb_true in E. subst. now destruct wave.
  - cbn [copies app markerTail]. now rewrite self_equal,IH.
Qed.
Theorem constructed_header wave width info :
  safe info=true ->
  boundary (delimiter wave width++info)=Some (mark wave width (padding info)).
Proof.
  intro H. pose proof (@run_end wave info (S (S width)) H) as R.
  pose proof (reserved_safe info H) as T.
  change (boundary (symbol wave::(copies (S (S width)) (symbol wave)++info))=
          Some (mark wave width (padding info))).
  unfold boundary. destruct wave;cbn [symbol spaces Nat.eqb orb] in *;now rewrite R,?T.
Qed.
Print Assumptions constructed_header.

Theorem closed_spelling wave width :
  boundary (delimiter wave width)=Some (mark wave width true).
Proof.
  pose proof (@constructed_header wave width [] eq_refl) as H.
  assert (R:forall s:Text,s++[]=s) by (induction s;cbn;congruence).
  rewrite R in H. exact H.
Qed.
Lemma no_return s : safe s=true -> rowText s=s.
Proof.
  induction s as [|x xs IH];[reflexivity|]. cbn [safe].
  destruct (reserved x) eqn:R;[discriminate|]. intro H.
  destruct xs as [|a xs].
  - cbn [rowText]. destruct (Nat.eqb x 13) eqn:C;[|reflexivity].
    apply eqb_true in C. subst. discriminate.
  - change (x::rowText (a::xs)=x::a::xs). now rewrite IH.
Qed.
Lemma header_plain wave width lang :
  rowText (delimiter wave width ++ token lang) = (delimiter wave width ++ token lang).
Proof.
  assert (D:forall x xs,rowText (x::xs)=x::rowText xs \/ (x=13 /\ xs=[])).
  { intros x [|a xs];[|now left]. cbn [rowText]. destruct (Nat.eqb x 13) eqn:H;
    [apply eqb_true in H;now right|now left]. }
  unfold delimiter. generalize (3+width). intro n. induction n as [|k IH].
  - apply no_return. exact (proj2 (any_language lang)).
  - cbn [copies app]. destruct (D (symbol wave) (copies k (symbol wave)++token lang))
      as [A|[A _]];[now rewrite A,IH|destruct wave;discriminate].
Qed.
Theorem emitted_header wave width lang :
  readFence (delimiter wave width ++ token lang)=
    Some (mark wave width (padding (token lang))).
Proof.
  rewrite physical_read,header_plain. apply constructed_header.
  exact (proj2 (any_language lang)).
Qed.
Print Assumptions emitted_header.

Require Import Paths Paste.
(* No grammar condition on a single payload row or on the list of
   rows. The opening, closing, and language are all computed here. *)
Theorem complete_code wave minimum lang payload broken rest :
  let w:=widthFor wave minimum payload in
  let f:=delimiter wave w in let open:=f++token lang in
  scan boundary broken None (open::payload++f::rest)=
  row open Opening::(map (fun x=>row x Code) payload ++
        row f Closing::scan boundary broken None rest).
Proof.
  cbn zeta. set (w:=widthFor wave minimum payload).
  eapply paste_closes_from_opener.
  - apply constructed_header. exact (proj2 (any_language lang)).
  - unfold closesLine. rewrite closed_spelling. unfold EditRender.closes.
    cbn [bare tilde extra]. rewrite leb_refl. now destruct wave.
  - change (ahead boundary (mark wave w (padding (token lang))) payload=false).
    pose proof (arbitrary_code_paste wave minimum payload) as H. fold w in H.
    assert (E:forall rows p, ahead boundary (mark wave w p) rows=
                             ahead boundary (mark wave w true) rows).
    { induction rows as [|x xs IH];intro p;[reflexivity|].
      cbn [ahead]. rewrite IH. unfold closesLine. now destruct (boundary x). }
    now rewrite E.
Qed.
Print Assumptions complete_code.
