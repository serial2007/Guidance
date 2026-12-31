(* Each text unit is encoded before concatenation. A raw exclamation
   cannot take the next opening bracket of a different owner. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender InlineProgram SourceLex SourceMarkup MathKernel MathProgram
 AuthoringProgram LinkLabel ImageSpelling AnchorFrame.

Lemma plain_unit refs prior x tail :
 noOpen tail ->
 Nat.eqb x 38=false -> Nat.eqb x 91=false -> Nat.eqb x 93=false ->
 Nat.eqb x 124=false -> Nat.eqb x 92=false -> Nat.eqb x 60=false ->
 Nat.eqb x 42=false -> Nat.eqb x 95=false -> Nat.eqb x 126=false ->
 Nat.eqb x 96=false -> Nat.eqb x 36=false -> Nat.eqb x 10=false ->
 nextToken refs prior (x::tail)=take 1 (TextRun [x]).
Proof.
 intros N A B C D E F G H I J K L.
 assert (O:Nat.eqb (peek tail) 91=false).
 { destruct tail as [|c cs];[reflexivity|]. change (Nat.eqb 91 c=false) in N.
   cbn [peek]. destruct (Nat.eqb c 91) eqn:Q;[apply eqb_true in Q;subst;discriminate|reflexivity]. }
 cbn [nextToken]. unfold lexicalStart,leading,punctuation,openMath.
 rewrite A,B,C,D,E,F,G,H,I,J,K,L,O. now destruct (Nat.eqb x 33).
Qed.

Theorem encoded_unit refs prior c tail : noOpen tail ->
 nextToken refs prior (labelUnit c++tail)=take (length (labelUnit c)) (TextRun [c]).
Proof.
 intro N. unfold labelUnit.
 repeat match goal with
 | |- context [if Nat.eqb c ?d then _ else _] =>
   let E:=fresh "E" in destruct (Nat.eqb c d) eqn:E;
   [apply eqb_true in E;subst c;reflexivity|]
 end.
 apply plain_unit;assumption.
Qed.
Lemma unit_frame c : flat (labelUnit c).
Proof.
 split;[apply safe_unit|]. unfold labelUnit.
 repeat match goal with
 | |- context [if Nat.eqb c ?d then _ else _] =>
   let E:=fresh "E" in destruct (Nat.eqb c d) eqn:E;[reflexivity|]
 end.
 cbn [any]. match goal with H:Nat.eqb c 96=false|-_=>now rewrite H end.
Qed.
Print Assumptions encoded_unit.
