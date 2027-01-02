(* Physical input is a list of UTF-16 units. ContainerProgram comes from
   the Clang AST of InlineContext::scan and the tight-list Reader gates.
   A level of zero denotes a quote. A positive level is a content column
   relative to its parent, not an offset into the source. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering Rank Balance FenceProgram FenceLexer ContainerProgram.
Set Implicit Arguments.

Definition suffixOf (s t:Text) := exists l:Text, s=l++t.
Lemma sameSuffix s : suffixOf s s.
Proof. exists []. reflexivity. Qed.

Lemma composeSuffix a b c : suffixOf a b -> suffixOf b c -> suffixOf a c.
Proof.
  intros [l E] [r F]. exists (l++r). now rewrite E,F,app_assoc.
Qed.
Lemma quote_drops q p : quote q=Some p ->
  exists c l, pendingText q=c::l++pendingText p.
Proof.
  destruct q as [s base extra]. unfold quote. cbn [pendingText spare].
  destruct (deep s extra);[discriminate|].
  destruct (quoteLength s) as [|n] eqn:N;[discriminate|].
  intro H. injection H as H. subst p. destruct s as [|c xs];[discriminate|].
  exists c,(firstn n xs). cbn [skipn pendingText]. now rewrite take_drop.
Qed.

(* Fuel in Rocq is a structural termination measure only. The C++ loop
   never stops early: every successful extension consumes a real unit. *)

Lemma item_suffix base width col s p :
  indentItem base width col s=Some p -> suffixOf s (pendingText p).
Proof.
  revert col. induction s as [|x xs IH]; intros col H; cbn [indentItem] in H.
  - injection H as H. subst. apply sameSuffix.
  - destruct (Nat.ltb col width).
    + destruct (horizontal x);[|discriminate].
      destruct (IH _ H) as [l E]. exists (x::l). now rewrite E.
    + injection H as H. subst. apply sameSuffix.
Qed.
Lemma follow_suffix width q p :
  follow width q=Some p -> suffixOf (pendingText q) (pendingText p).
Proof.
  destruct width as [|w];cbn [follow].
  - intro H. destruct (quote_drops q H) as [c [l E]]. exists (c::l). exact E.
  - apply item_suffix.
Qed.
Lemma stay_suffix levels q :
  suffixOf (pendingText q) (pendingText (position (stay levels q))).
Proof.
  revert q. induction levels as [|w ws IH];intro q;[apply sameSuffix|].
  cbn [stay]. destruct (follow w q) as [p|] eqn:E;[|apply sameSuffix].
  eapply composeSuffix;[apply (follow_suffix w q E)|apply IH].
Qed.

(* A tab expands by one through four columns. At most three columns
   survive a list marker, even after crossing several nested ancestors. *)

(* The physical line recognizer is applied after matching every ancestor.
   A mismatching prefix consumes no character of that rejected ancestor. *)
Lemma complete_path ws q :
  complete (stay ws q)=true -> kept (stay ws q)=ws.
Proof.
  revert q. induction ws as [|w ws IH];intro q;[reflexivity|].
  cbn [stay]. destruct (follow w q) as [p|] eqn:E;[|discriminate].
  cbn [complete kept]. intro H. now rewrite (IH _ H).
Qed.

Theorem release_scope levels marker indent s :
  complete (stay levels (pos s 0 0))=false ->
  scan (context levels marker indent) s=scan (context levels None indent) s.
Proof. unfold scan. cbn [parents active openingIndent]. intro H. now rewrite H. Qed.

Definition genuineCloser m p :=
  andb (negb (deep (pendingText p) (spare p)))
       (closesLine boundary m (rowText (pendingText p))).
Theorem held_inside levels m indent s :
  let d:=stay levels (pos s 0 0) in
  complete d=true ->
  scan (context levels (Some m) indent) s =
  if genuineCloser m (position d) then
    view Close (position d) (context levels None indent)
  else view Payload (position d) (context levels (Some m) indent).
Proof.
  intros d C. unfold scan. cbn [parents active openingIndent].
  pose proof (complete_path levels _ C) as K. fold d in K |- *. rewrite C,K.
  unfold insideScope,token,genuineCloser,closesLine. rewrite physical_read.
  destruct (deep _ _);[reflexivity|].
  destruct (boundary _) as [t|];[|reflexivity]. cbn [consume].
  rewrite close_exact. now destruct (EditRender.closes m t).
Qed.

(* transform protects one actual space, never a marker or a neighbouring
   character. The chosen offset is relative to the unconsumed suffix. *)

(* An implicit continuation is a distinct paragraph only on its first
   inline event. This applies equally to a span-first link/emphasis and a
   text-first line. Neither empty items nor embedded table/code events
   create a second host. *)

Fixpoint implicitParagraphs events pending closed noList table html code :=
  match events with
  | 0=>0
  | S n=>if needsParagraph pending closed noList table html code
    then S (implicitParagraphs n false false noList table html code)
    else implicitParagraphs n pending closed noList table html code
  end.

(* A row in this projection retains its real prefix, including tabs
   consumed by ancestors. Widths and positions are never serialized. *)
Definition BoundRow := (Text * Observation)%type.
Definition bind ctx s : BoundRow :=
  let o:=scan ctx s in (firstn (prefixLength s o) s,o).
Definition rawLine (r:BoundRow) := fst r ++ pendingText (body (snd r)).
Fixpoint prepare ctx (lines:list Text) : list BoundRow :=
  match lines with
  | []=>[]
  | s::rest=>let r:=bind ctx s in r::prepare (next (snd r)) rest
  end.
Fixpoint outgoing ctx (lines:list Text) : Context :=
  match lines with
  | []=>ctx
  | s::rest=>outgoing (next (scan ctx s)) rest
  end.

Definition serialize frame :=
  match map rawLine frame with
  | []=>[]
  | s::rest=>flatten (rows s rest)
  end.

(* Dependency closure for a splice. An old suffix is reusable when the
   entire ordered level stack, marker and indentation agree. No assumed
   synchronizing row is needed; in particular an unmatched opener can
   change every later projected role. *)
Definition sameContext (a b:Context) : {a=b}+{a<>b}.
Proof. repeat decide equality. Defined.
Fixpoint joinSuffix current old (xs:list Text) :=
  match xs with
  | []=>[]
  | x::tail=>if sameContext current old then prepare old xs
    else bind current x::joinSuffix (next (scan current x)) (next (scan old x)) tail
  end.
