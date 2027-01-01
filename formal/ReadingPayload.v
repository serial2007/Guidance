(* The same entity codec protects bases, readings and styled spans.
   Keys and tag punctuation never come from a decoded character. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rank Restriction SourceLex SourceMarkup
 AuthoringProgram CodeCell ReadingProgram.
Lemma label_single : singlePass labelUnit.
Proof.
 intros c rest n. unfold labelUnit.
 repeat match goal with
 | |- context [if Nat.eqb c ?d then _ else _] =>
   let E:=fresh "E" in destruct (Nat.eqb c d) eqn:E;
   [apply eqb_true in E;subst c;reflexivity|]
 end.
 cbn [app decode]. match goal with H:Nat.eqb c 38=false|-_=>now rewrite H end.
Qed.
Lemma label_read s : entities (writeLabel s)=s.
Proof.
 assert (W:writeLabel s=flat_map labelUnit s) by (induction s;cbn [writeLabel flat_map];congruence).
 rewrite W. apply every_atom,label_single.
Qed.
Lemma no_tag_atom c rest :
 dropWhile (fun v=>negb (Nat.eqb v 60)) (labelUnit c++rest)=
 dropWhile (fun v=>negb (Nat.eqb v 60)) rest.
Proof.
 unfold labelUnit. repeat match goal with
 | |- context [if Nat.eqb c ?d then _ else _] =>
   let E:=fresh "E" in destruct (Nat.eqb c d) eqn:E;[reflexivity|] end.
 cbn [app dropWhile]. match goal with H:Nat.eqb c 60=false|-_=>now rewrite H end.
Qed.
Definition noteEnd s:=dropWhile (fun v=>negb (Nat.eqb v 60)) s.
Lemma reading_stop s tail:noteEnd (writeLabel s++closing++tail)=closing++tail.
Proof.
 induction s;[reflexivity|]. unfold noteEnd in *. cbn [writeLabel]. rewrite <-app_assoc,no_tag_atom. exact IHs.
Qed.
Definition readNote wire :=
 let rest:=noteEnd wire in
 (entities (firstn (length wire-length rest) wire),rest).
Theorem entire_note s tail :
 readNote (writeLabel s++closing++tail)=(s,closing++tail).
Proof. unfold readNote. now rewrite reading_stop,length_app,cancel_end,keep_prefix,label_read. Qed.

Print Assumptions entire_note.
