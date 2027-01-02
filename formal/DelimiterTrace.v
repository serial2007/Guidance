(* Reconstruct absolute positions from a lexical stream. No uniqueness
   of text, delimiter, or rendered object is required. Positions are
   source indices, never QTextDocument screen coordinates. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations StringEditor Balance Rank Bridge SourceLex
  SourceMarkup LocationProgram LocationLoop DelimiterLocation DelimiterCuts
  FormulaLocation.
Set Implicit Arguments.

(* lower_bound on a strictly increasing sequence, followed by the C++
   anchor equality check. A hole denotes a literal one-unit spelling. *)
Fixpoint lookup p ts :=
  match ts with
  | []=>token p p p
  | x::rest=>if Nat.ltb (anchor x) p then lookup p rest
             else if Nat.eqb (anchor x) p then x else token p p p
  end.

(* The occurrence index here holds every lexical piece. The concrete
   CursorMap is sparse: dropping unrelated entries is admissible. *)
Fixpoint index (keep:SourceMarkup.Token->bool) base ts :=
  match ts with
  | []=>[]
  | t::rest=>
    let z:=base+length (slice t) in
    let more:=index keep z rest in
    if keep t then object base z::more else more
  end.
Definition positive pieces := forall t, In t pieces -> slice t<>[].

Lemma seek keep earlier t later :
  positive earlier -> keep t=true ->
  forall base, let a:=base+length (flat_map slice earlier) in
  lookup a (index keep base (earlier++t::later))=object a (a+length (slice t)).
Proof.
  intros P K. induction earlier as [|u earlier IH];intro base.
  - cbn [flat_map length app index]. rewrite zero,K.
    cbn [lookup object anchor]. now rewrite never_self,MathScope.eq_refl_nat.
  - cbn [app flat_map index]. rewrite length_app,assoc.
    specialize (IH (fun v V=>P v (or_intror V)) (base+length (slice u))).
    destruct (keep u);[|exact IH].
    cbn [lookup object anchor].
    assert (L:Nat.ltb base (base+length (slice u)+length (flat_map slice earlier))=true).
    { unfold Nat.ltb. apply le_bool. eapply trans;[|apply plus_left].
      pose proof (P u (or_introl eq_refl)) as N. destruct (slice u);[congruence|].
      cbn [length]. rewrite succ. apply le_n_S,plus_left. }
    now rewrite L.
Qed.

Theorem index_correct refs s keep earlier t later (outer:Text) :
  tokens refs s=earlier++t::later -> keep t=true ->
  let prefix:=outer++flat_map slice earlier in
  let table:=index keep (length outer) (tokens refs s) in
  complete (lookup (length prefix) table) (outer++s)
           prefix (slice t) (flat_map slice later).
Proof.
  intros E K. pose proof (@every_token refs s earlier t later outer E) as H.
  assert (P:positive earlier).
  { intros x X. eapply (all_positive (length s) refs None s). unfold tokens in E. rewrite E.
    clear -X. induction earlier as [|y ys IH];[contradiction|].
    destruct X as [A|A];[now left|right;auto]. }
  cbn zeta. rewrite length_app,E,(@seek keep earlier t later P K).
  cbn zeta in H. unfold complete,extent in H |- *.
  cbn [first object shift last] in H |- *.
  pose proof (@all_positive (length s) refs None s t) as N.
  unfold tokens in E. rewrite E in N. assert (B:slice t<>[]).
  { apply N. clear. induction earlier;cbn;auto. }
  assert (L:forall k,k+length (slice t)<>0).
  { intro k. destruct (slice t);[contradiction|]. cbn [length]. rewrite succ. discriminate. }
  rewrite <-succ,past_positive,assoc in H;[|apply L].
  rewrite past_positive;[exact H|apply L].
Qed.

(* Recompute the locations in the resulting version even if the edit
   invalidated the previous segmentation. This theorem concerns the
   source request semantics, not the delivery of Qt notifications. *)

(* A pair of bracketed ranges makes ONE image token. The destination
   must start immediately after the label. The object begins at '!',
   so neither bracket pair can remain in the removed occurrence. *)
