(* The scanner's unmatched closer stack, not a handpicked syntax sample,
   determines the completion. The theorem includes escaped trailing
   characters, block comments, strings and arbitrary bracket depth. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations ScopeProgram ScopeNative Scopes RepairKernel RecoveryProgram Recovery.
Set Implicit Arguments.
Definition quoteOK q := q=0 \/ q=34 \/ q=39.
Fixpoint stackOK (s:Text) :=
  match s with []=>True | c::r=>(c=41 \/ c=93 \/ c=125) /\ stackOK r end.
Definition validState st :=
  match st with
  | Failed=>True
  | Plain s q | Escape s q=>stackOK s /\ quoteOK q
  | Slash s | Comment s _=>stackOK s
  end.
Lemma opener c : cssCloser c=0 \/ cssCloser c=41 \/ cssCloser c=93 \/ cssCloser c=125.
Proof. unfold cssCloser. destruct (Nat.eqb c 40),(Nat.eqb c 91),(Nat.eqb c 123);auto. Qed.
Lemma quote_char c : quoted c=true -> quoteOK c.
Proof.
  unfold quoted,quoteOK. destruct (Nat.eqb c 39) eqn:A,(Nat.eqb c 34) eqn:B;
    try discriminate;try apply eqb_true in A;try apply eqb_true in B;auto.
Qed.
Lemma normal c s q : stackOK s -> quoteOK q -> validState (cssNormal s q c).
Proof.
  intros A B. unfold cssNormal. destruct (Nat.eqb c 92);[now split|].
  destruct (negb (Nat.eqb q 0)).
  - destruct (Nat.eqb q c), (Nat.eqb c LF);cbn [validState]; unfold quoteOK in *;auto.
  - destruct (quoted c) eqn:C;[split;[assumption|now apply quote_char]|].
    destruct (Nat.eqb c 47);[assumption|].
    destruct (negb (Nat.eqb (cssCloser c) 0)) eqn:D.
    + split;[|now left]. split;[|assumption].
      destruct (opener c) as [Z|Z];[now rewrite Z in D|exact Z].
    + destruct (cssEnd c);[|split;[assumption|now left]].
      destruct s as [|x xs];[exact I|]. destruct (Nat.eqb x c);[split;[exact (proj2 A)|now left]|exact I].
Qed.
Lemma css_invariant input : forall st, validState st -> validState (cssRun st input).
Proof.
  induction input as [|c s IH];intros st V;[exact V|].
  cbn [cssRun]. apply IH. destruct st;cbn [cssNext validState] in *.
  - apply normal;tauto.
  - exact V.
  - destruct (Nat.eqb c 42);[assumption|apply normal;[assumption|now left]].
  - destruct (andb _ _);[split;[assumption|now left]|assumption].
  - exact I.
Qed.

Definition closeQuote q stack := if Nat.eqb q 0 then stack else q::stack.
Definition completion st :=
  match st with
  | Plain s q=>closeQuote q s
  | Escape s q=>32::closeQuote q s
  | Slash s=>32::s
  | Comment s _=>42::47::s
  | Failed=>[]
  end.
Lemma balance s : stackOK s -> cssRun (Plain s 0) s=Plain [] 0.
Proof.
  induction s as [|x s IH];[reflexivity|].
  intros [[E|[E|E]] V];subst x;exact (IH V).
Qed.
Lemma sealQuote s q : stackOK s -> quoteOK q ->
  cssRun (Plain s q) (closeQuote q s)=Plain [] 0.
Proof. intros V [E|[E|E]];subst q;exact (balance s V). Qed.
Lemma supply st :
  validState st -> st<>Failed -> cssRun st (completion st)=Plain [] 0.
Proof.
  destruct st as [s q|s q|s|s star|];cbn [validState];intros V N.
  - now apply sealQuote.
  - exact (@sealQuote s q (proj1 V) (proj2 V)).
  - exact (balance s V).
  - destruct star;exact (balance s V).
  - contradiction.
Qed.
Theorem every_css_input input :
  let st:=cssRun (Plain [] 0) input in
  match st with
  | Failed=> forall extra,closedCss (input++extra)=false
  | _=> closedCss (input++completion st)=true
  end.
Proof.
  intro st. assert (V:validState st).
  { apply css_invariant. split;[exact I|now left]. }
  destruct st eqn:E.
  all: try (unfold closedCss;rewrite css_join;fold st;rewrite E,supply;[reflexivity|assumption|discriminate]).
  intro extra. unfold closedCss. rewrite css_join. fold st. rewrite E,sticky. reflexivity.
Qed.

Definition cssOwner input := unitOf (60::input) false true (negb (closedCss input)) false 0.
Lemma css_diagnostic input : snd (solo (cssOwner input))=negb (closedCss input).
Proof. unfold cssOwner,solo,output,damaged. destruct (closedCss input);reflexivity. Qed.
Theorem repair_css input top paired :
  let st:=cssRun (Plain [] 0) input in
  let fixed:=input++completion st in
  closedCss input=false -> st<>Failed ->
  snd (solo (cssOwner input))=true /\
  fieldEvent (stationary true) top paired (cssOwner fixed)=Wait /\
  fieldEvent (deliveredEvent true true) top paired (cssOwner fixed)=Install /\
  snd (solo (cssOwner fixed))=false.
Proof.
  intros st fixed D N.
  assert (C:closedCss fixed=true).
  { unfold fixed,closedCss. rewrite css_join. fold st.
    rewrite supply;[reflexivity|apply css_invariant;split;[exact I|now left]|assumption]. }
  rewrite cell_decision,!css_diagnostic,D,C. repeat split.
Qed.
Print Assumptions every_css_input.
Print Assumptions repair_css.
(* Paired inline tags. Names are equality classes of the case-folded
   spelling. The most recently opened tag is always the next to close. *)
Definition tagsMissing st :=
  match unfinished st with []=>false | _=>true end.
Fixpoint closeStack row (xs:list (nat*nat)) :=
  match xs with []=>[] | (name,_)::rest=>EndTag name row::closeStack row rest end.
Lemma pop_order xs : forall barrier row faults_ links_,
  let result:=tagRun barrier (tags xs faults_ links_) (closeStack row xs) in
  pendingTags result=[] /\ faults result=faults_.
Proof.
  induction xs as [|[name origin] xs IH];intros limit row bad pairs;[now split|].
  cbn [closeStack tagRun tagStep closesTag andb].
  assert (Nat.eqb name name=true) as E by (induction name;now cbn).
  rewrite E. apply IH.
Qed.
Theorem tag_completion row pending name origin barrier links_ :
  let st:=tags ((name,origin)::pending) [] links_ in
  let after:=tagRun barrier st (closeStack row (pendingTags st)) in
  tagsMissing st=true /\ tagsMissing after=false.
Proof.
  intros st after.
  destruct (pop_order ((name,origin)::pending) barrier row [] links_) as [A B].
  split;[reflexivity|]. unfold tagsMissing,unfinished.
  change (pendingTags after=[]) in A. change (faults after=[]) in B.
  now rewrite A,B.
Qed.
Definition tagOwner body st := unitOf (60::body) false true (tagsMissing st) false 0.
Lemma tagVerdict body st : snd (solo (tagOwner body st))=tagsMissing st.
Proof. unfold tagOwner,solo,damaged,output. destruct (tagsMissing st);reflexivity. Qed.
Theorem html_leave body row pending name origin barrier links_ :
  let st:=tags ((name,origin)::pending) [] links_ in
  let fixed:=tagRun barrier st (closeStack row (pendingTags st)) in
  snd (solo (tagOwner body st))=true /\
  fieldEvent (stationary true) false false (tagOwner body fixed)=Wait /\
  fieldEvent (deliveredEvent true true) false false (tagOwner body fixed)=Install /\
  snd (solo (tagOwner body fixed))=false.
Proof.
  intros st fixed.
  destruct (tag_completion row pending name origin barrier links_) as [A B].
  change (tagsMissing st=true) in A. change (tagsMissing fixed=false) in B.
  rewrite cell_decision,!tagVerdict,A,B. repeat split.
Qed.
Lemma release_ends block stack : forall bad,
  match fst (releaseTags block stack bad) with
  | []=>True
  | (name,_)::_=>block name=true end.
Proof.
  induction stack as [|[name row] more IH];intro bad;[exact I|].
  cbn [releaseTags]. destruct (block name) eqn:E;[exact E|apply IH].
Qed.
Theorem no_distant_partner name row other wrong :
  let before:=tags [(name,row)] wrong [] in
  let '(stack,bad):=releaseTags (fun _=>false) (pendingTags before) (faults before) in
  let after:=tagStep row (tags stack bad []) (EndTag name other) in
  links after=[] /\ faults after=other::row::wrong.
Proof. split;reflexivity. Qed.
Theorem rejected_tag_cannot_extend barrier st name i :
  noteOpen barrier st true name i=st.
Proof. reflexivity. Qed.
Print Assumptions html_leave.
Print Assumptions no_distant_partner.
Print Assumptions rejected_tag_cannot_extend.
