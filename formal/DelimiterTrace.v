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
Theorem after_requests limit d requests refs keep earlier t later outer :
  let s:=units (source (run (send limit) d requests)) in
  tokens refs s=earlier++t::later -> keep t=true ->
  let prefix:=outer++flat_map slice earlier in
  complete (lookup (length prefix) (index keep (length outer) (tokens refs s)))
           (outer++s) prefix (slice t) (flat_map slice later).
Proof. intros. now apply index_correct. Qed.

(* A pair of bracketed ranges makes ONE image token. The destination
   must start immediately after the label. The object begins at '!',
   so neither bracket pair can remain in the removed occurrence. *)
Theorem image_edges outer pre input a z :
  close Label (S (length pre)) input=Some a ->
  close Target (S a) (skipn (a-length pre) input)=Some z ->
  exists label target tail,
    let raw:=33::91::label++93::40::target++[41] in
    input=91::label++93::40::target++41::tail /\
    complete (shift (length outer) (object (length pre) (S z)))
      ((outer++pre)++33::input) (outer++pre) raw tail.
Proof.
  intros A Z. apply paired in A as [l [r [f [E [_ [_ L]]]]]].
  subst a. cbn [opener closer] in E. subst input.
  assert (X:S (S (length pre))+length l-length pre=S (S (length l))).
  { replace (S (S (length pre))+length l) with (length pre+S (S (length l)))
      by now rewrite !succ. apply sub_plus. }
  assert (D:forall (v:Text), skipn (S (length v)) (v++93::r)=r).
  { induction v;[reflexivity|exact IHv]. }
  rewrite X in Z. change (close Target (S (S (S (length pre))+length l)) (skipn (S (length l)) (l++93::r))=Some z) in Z. rewrite D in Z. clear D.
  apply paired in Z as [t [suffix [g [R [_ [_ J]]]]]].
  cbn [opener closer] in R. subst r z. exists l,t,suffix. cbn zeta. split;[reflexivity|].
  unfold opener,closer,isTag,isTarget. cbn beta iota.
  set (raw:=33::91::l++93::40::t++[41]).
  replace (33::91::l++93::40::t++41::suffix) with (raw++suffix)
    by (unfold raw;cbn [app];rewrite <-app_assoc;cbn [app];rewrite <-app_assoc;reflexivity).
  assert (Y:length pre+length raw=S (S (S (S (S (length pre))+length l))+length t)).
  { unfold raw. cbn [length]. rewrite !length_app. cbn [length].
    rewrite length_app. cbn [length]. rewrite !succ,zero,!StringEditor.assoc. reflexivity. }
  rewrite <-Y. apply translate_and_replace. discriminate.
Qed.
Print Assumptions index_correct.
Print Assumptions after_requests.
Print Assumptions image_edges.
