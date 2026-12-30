(* The scanner and row diagnostics are joined only after the closer
   has actually been found. No assumption of an accepted repair. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender MathKernel ScopeProgram MathProgram MathScope ScopeNative Scopes.
Set Implicit Arguments.

(* A body may contain quoted units, display line breaks and arbitrary
   non-delimiter text. It need not be valid TeX. A terminal slash is
   deliberately excluded: it would consume the proposed closing edge. *)
Inductive Body (d m:bool) : Text->Prop :=
| EmptyBody : Body d m []
| Head x xs : x<>92 -> (d=true -> x<>36) -> stopsInline m x=false ->
  Body d m xs -> Body d m (x::xs)
| Pair y xs : quotesNext 92 y=true -> closesMath d m 92 y=false ->
  Body d m xs -> Body d m (92::y::xs).

Lemma one d m x xs :
  x<>92 -> (d=true -> x<>36) -> stopsInline m x=false ->
  closeAt d m (x::xs)=bump 1 (closeAt d m xs).
Proof.
  intros N D B.
  assert (A:closesMath d m x (peek xs)=false).
  { unfold closesMath. destruct d.
    - now rewrite (lit_false (D eq_refl)).
    - now rewrite (lit_false N). }
  destruct xs as [|y ys].
  - cbn [closeAt]. now rewrite A,B.
  - now rewrite MathScope.advance,A,B,(no_quoted_head N).
Qed.
Lemma carry d m body tail : Body d m body ->
  closeAt d m (body++tail)=bump (length body) (closeAt d m tail).
Proof.
  intro H. induction H as [|x xs N D B P IH|y xs Q C P IH].
  - cbn [app]. now destruct (closeAt d m tail).
  - cbn [length app]. rewrite (@one d m x _ N D B),IH.
    now destruct (closeAt d m tail).
  - cbn [length app]. rewrite MathScope.advance. cbn [peek].
    rewrite C,Q,IH. destruct (closeAt d m tail),m;reflexivity.
Qed.
Theorem supply_end d m body : Body d m body ->
  closeAt d m body=None /\
  forall tail, closeAt d m (body++endToken d m++tail)=Some (length body).
Proof.
  intro H. split.
  - pose proof (carry [] H) as C.
    assert (E:body++[]=body) by (clear;induction body;cbn;congruence).
    now rewrite E in C.
  - intro tail. rewrite carry by exact H.
    assert (E:closeAt d m (endToken d m++tail)=Some 0)
      by (apply first_close;constructor).
    rewrite E. cbn [bump]. now rewrite <-plus_n_O.
Qed.

(* The tail in pairedTail consists of normalized literal events,
   including decoded punctuation entities. An ampersand never matches.
   Parentheses of a child cannot discharge the parent's obligation. *)
Lemma no_escape (m:bool) :
  pairedTail [if m then 91 else 40] []=false.
Proof. now destruct m. Qed.
Lemma ampersand s rest :
  pairedTail s (38::rest)=pairedTail s rest.
Proof. reflexivity. Qed.
Lemma child_pairs s rest x :
  pairedTail (x::s) (40::41::rest)=pairedTail (x::s) rest /\
  pairedTail (x::s) (91::93::rest)=pairedTail (x::s) rest.
Proof. now split. Qed.
Lemma ordinary_escape m rest :
  mathFault false m ((if m then 93 else 41)::rest)=false.
Proof. now destruct m. Qed.

(* Closed spans are replaced by x except for physical line breaks.
   These units cannot trigger the dollar/backslash fault detector. *)
Fixpoint hasMarker (s:Text) :=
  match s with
  | []=>false
  | c::xs=>orb (orb (Nat.eqb c 36) (Nat.eqb c 92)) (hasMarker xs)
  end.
Lemma inert s : hasMarker (map maskUnit s)=false.
Proof.
  induction s as [|x xs IH];[reflexivity|].
  cbn [map hasMarker]. rewrite IH. unfold maskUnit.
  destruct (Nat.eqb x 10) eqn:E;[apply eqb_true in E;now subst|reflexivity].
Qed.
(* QStringView::trimmed tests emptiness. The concrete Unicode space
   observations at this boundary are input data, not a claim that every
   matched pair creates an object. *)
Section Receipt.
Variable whitespace:nat->bool.
Fixpoint ink (xs:Text) :=
  match xs with []=>false | x::tail=>orb (negb (whitespace x)) (ink tail) end.
Definition fault d m (slot:Text) (prose:Text) :=
  match closeAt d m slot with
  | None=>mathFault d m prose
  | Some k=>if ink (firstn k slot) then hasMarker (map maskUnit (beginToken d m++firstn k slot++endToken d m))
             else mathFault d m prose
  end.
Definition part d m grid_ raw_ slot prose :=
  unitOf raw_ false grid_ false (fault d m slot prose) 0.

(* One witness of nonblank payload is enough to avoid a whitespace-only
   object. It may be any unit, not a particular device, sample or tag. *)
Definition openPart d m body := beginToken d m++body.
Definition fixedPart d m body := openPart d m body++endToken d m.
Lemma repair_source d m body :
  let old:=openPart d m body in
  splice old (length old) 0 (endToken d m)=fixedPart d m body.
Proof.
  intro old. unfold fixedPart.
  assert (E:old++[]=old) by (clear;induction old;cbn;congruence).
  pose proof (empty_owner old [] (endToken d m)) as H.
  rewrite E in H. rewrite H. now destruct d,m.
Qed.

Theorem any_scan d m grid_ body prose :
  (forall k,First d m body k -> ink (firstn k body)=true ->
      snd (solo (part d m grid_ (openPart d m body) body prose))=false) /\
  ((forall k,~First d m body k) ->
      snd (solo (part d m grid_ (openPart d m body) body prose))=mathFault d m prose).
Proof.
  unfold solo,part,damaged,output,literal,report. cbn [grid code raw structuralFault inlineFault snd].
  unfold fault. split.
  - intros k H E. apply first_close in H. now rewrite H,E,inert.
  - intro H. apply no_partial_match in H. rewrite H.
    unfold openPart. now destruct d,m,(mathFault _ _ _).
Qed.

Theorem repair d m grid_ body prose :
  Body d m body -> ink body=true ->
  let old:=openPart d m body in
  let next:=splice old (length old) 0 (endToken d m) in
  let pending:=part d m grid_ old body prose in
  let restored:=part d m grid_ next (body++endToken d m) prose in
  next=fixedPart d m body /\
  solo pending=(pending,mathFault d m prose) /\
  solo restored=(restored,false) /\
  closeAt d m (body++endToken d m)=Some (length body).
Proof.
  intros B I old next pending restored.
  destruct (supply_end B) as [N Y].
  assert (C:closeAt d m (body++endToken d m)=Some (length body)).
  { specialize (Y []). now destruct d,m. }
  split;[apply repair_source|]. split.
  - apply (f_equal (pair pending)).
    exact (proj2 (any_scan d m grid_ body prose) (proj1 (no_partial_match _ _ _) N)).
  - split;[|exact C]. apply (f_equal (pair restored)).
    unfold restored,part,output,damaged. cbn [code inlineFault structuralFault raw].
    unfold fault. rewrite C,keep_prefix,I,inert. reflexivity.
Qed.

(* No restriction on the number, ink, faults or contents of the
   neighbouring fields. The previous grid row may itself be malformed. *)
Theorem field_repair prefix suffix d m body prose :
  Body d m body -> ink body=true ->
  let old:=openPart d m body in
  let next:=splice old (length old) 0 (endToken d m) in
  let before:=part d m true old body prose in
  let after:=part d m true next (body++endToken d m) prose in
  exists l r,
    parseUnits (prefix++before::suffix)=l++(before,mathFault d m prose)::r /\
    parseUnits (prefix++after::suffix)=l++(after,false)::r.
Proof.
  intros B I old next before after.
  destruct (@isolated_replacement prefix before after suffix eq_refl eq_refl)
    as [l [r [A Z]]].
  destruct (@repair d m true body prose B I) as [_ [X [Y _]]].
  exists l,r. change (solo before=(before,mathFault d m prose)) in X. change (solo after=(after,false)) in Y.
  now rewrite X in A; rewrite Y in Z.
Qed.

(* A display opener occupies its own physical row, so its ordinary
   Markdown escape candidate has empty tail. The payload following LF
   may itself cover any number of ordinary continuation rows. *)
Theorem block_repair d body :
  Body d true body -> ink body=true ->
  let slot:=LF::body in
  let before:=part d true false (beginToken d true) slot [] in
  let next:=splice (openPart d true slot) (length (openPart d true slot)) 0 (endToken d true) in
  solo before=(before,true) /\
  next=fixedPart d true slot /\
  closeAt d true (slot++endToken d true)=Some (length slot) /\
  fault d true (slot++endToken d true) []=false /\
  forall tail, closeAt d true (slot++endToken d true++tail)=Some (length slot).
Proof.
  intros B I slot before next.
  assert (A:Body d true slot).
  { apply Head;[discriminate|intros;discriminate|reflexivity|exact B]. }
  assert (E:ink slot=true) by (cbn [slot ink];rewrite I;now destruct (whitespace LF)).
  destruct (supply_end A) as [N H].
  assert (C:closeAt d true (slot++endToken d true)=Some (length slot)).
  { specialize (H []). now destruct d. }
  split.
  - unfold solo,before,part,damaged,output,fault.
    cbn [raw code structuralFault inlineFault]. rewrite N. now destruct d.
  - split;[apply repair_source|]. split;[exact C|]. split;[|exact H].
    unfold fault. now rewrite C,keep_prefix,E,inert.
Qed.

Theorem empty_payload d m prose :
  fault d m (endToken d m) prose=mathFault d m prose.
Proof. now destruct d,m. Qed.
End Receipt.
Print Assumptions supply_end.
Print Assumptions any_scan.
Print Assumptions field_repair.
Print Assumptions block_repair.
Print Assumptions empty_payload.
