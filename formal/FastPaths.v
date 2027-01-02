(* Bypasses are justified by the same characters that can be changed by
   the full scanners. No property of the callback list is needed. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations SourceLex InlineProgram MathKernel MathProgram
 InlineScope HtmlProgram HtmlOwnership FastProgram.
Set Implicit Arguments.

Lemma none_or a b : orb a b=false -> a=false /\ b=false.
Proof. destruct a,b;intuition discriminate. Qed.
Lemma none_cons (p:nat->bool) c t : negb (any p (c::t))=true ->
 p c=false /\ negb (any p t)=true.
Proof. cbn [any]. now destruct (p c);[discriminate|auto]. Qed.

Lemma not_marker c : hiddenMarker c=false ->
 Nat.eqb c 60=false /\ Nat.eqb c 96=false /\ Nat.eqb c 36=false /\ Nat.eqb c 92=false.
Proof.
 unfold hiddenMarker. intro H. apply none_or in H as [H L]. apply none_or in H as [H D].
 apply none_or in H as [U T]. auto.
Qed.
Theorem projection_empty xs : skipBytes (originalUnits xs)=true ->
 shielded xs=originalUnits xs.
Proof.
 induction xs as [|[c a b] t IH];[reflexivity|]. intro H.
 destruct (@none_cons hiddenMarker c (originalUnits t) H) as [M R].
 destruct (not_marker _ M) as [_ [_ [D L]]].
 change (syntaxUnit a b c::shielded t=c::originalUnits t).
 unfold syntaxUnit,mathToken. rewrite M,D,L,(IH R). now destruct a,b.
Qed.

(* The MD4C damage reducer sees only row-local substrings of normal
   text. Show this for every such substring, not only a full row. *)
