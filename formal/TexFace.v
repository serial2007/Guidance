(* Selection before glyph fallback. The explicit face, if any, belongs
   to the surrounding math scope. Text-only state may be changed by
   declarations or nested text groups, with no effect on math atoms. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender TexFaceProgram.
Set Implicit Arguments.

Inductive TextStep := Change (face:nat) | Group (request:option nat).
Fixpoint textSteps roman italic state steps :=
 match steps with
 | []=>state
 | Change f::more=>textSteps roman italic (textChange state f) more
 | Group request::more=>textSteps roman italic (enter (mathFace state) request roman italic) more
 end.
Theorem scoped roman italic steps : forall st,
 mathFace (textSteps roman italic st steps)=mathFace st.
Proof.
 induction steps as [|[f|request] steps IH];intro st;[reflexivity| |];
  cbn [textSteps];now rewrite IH.
Qed.
Theorem nested_math math request roman italic steps variable :
 embedded (textSteps roman italic (enter math request roman italic) steps)
          variable roman italic=faceOf math variable roman italic.
Proof. unfold embedded. now rewrite scoped. Qed.
Theorem letter_and_number request roman italic steps :
 let st:=textSteps roman italic (enter None request roman italic) steps in
 embedded st true roman italic=italic /\ embedded st false roman italic=roman.
Proof. cbn zeta. now rewrite !nested_math. Qed.
Theorem explicit_math f request roman italic steps variable :
 embedded (textSteps roman italic (enter (Some f) request roman italic) steps)
          variable roman italic=f.
Proof. now rewrite nested_math. Qed.
Theorem text_default roman italic :
 textFace (enter None None roman italic)=roman.
Proof. reflexivity. Qed.
Print Assumptions letter_and_number.
Print Assumptions explicit_math.
Print Assumptions text_default.
