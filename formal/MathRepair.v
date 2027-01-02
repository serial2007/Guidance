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

(* Closed spans are replaced by x except for physical line breaks.
   These units cannot trigger the dollar/backslash fault detector. *)
Fixpoint hasMarker (s:Text) :=
  match s with
  | []=>false
  | c::xs=>orb (orb (Nat.eqb c 36) (Nat.eqb c 92)) (hasMarker xs)
  end.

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

(* No restriction on the number, ink, faults or contents of the
   neighbouring fields. The previous grid row may itself be malformed. *)

(* A display opener occupies its own physical row, so its ordinary
   Markdown escape candidate has empty tail. The payload following LF
   may itself cover any number of ordinary continuation rows. *)

End Receipt.
