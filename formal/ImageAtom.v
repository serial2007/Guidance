(* Encode label data before appending structural metadata. Keep the
   origin of an entity through the independent source decoder. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender NativeEdit LinkLabel SourceMarkup AuthoringProgram ImageLabelProgram.

Definition emitted c :=
 match labelUnit c with
 | h::_=>if Nat.eqb h 38 then quoted c else plain c
 | []=>plain c end.
Lemma atomic c suffix :
 (match labelUnit c++suffix with
  | h::t=>imageUnit h t | []=>([],[]) end)=([emitted c],suffix) /\
 snd (emitted c)=c /\ scan [emitted c] 0 None=None.
Proof.
 unfold emitted,labelUnit.
 repeat match goal with
 | |- context [if Nat.eqb c ?d then _ else _] =>
   let E:=fresh "E" in destruct (Nat.eqb c d) eqn:E;
   [apply eqb_true in E;subst c;repeat split;reflexivity|]
 end.
 cbn [app imageUnit].
 repeat match goal with H:Nat.eqb c ?d=false |- _=>rewrite H end.
 cbn [plain scan]. unfold delimiter.
 repeat match goal with H:Nat.eqb c ?d=false |- _=>rewrite H end.
 repeat split.
 unfold imageUnit. now rewrite E.
Qed.
