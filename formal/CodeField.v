(* A code field must also deliver its decoded language and content to
   the same display projection used by other table cells. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender SourceLex SourceMarkup InlineProgram InlineScope
 FenceProgram FenceLexer CodeCell SourceLayers.
Open Scope md_scope.
Lemma no_style name : admitted languageByte name=true ->
 findText cellStyleMarker name=None.
Proof.
 induction name as [|c t IH];intro A;[reflexivity|].
 cbn [admitted] in A. destruct (languageByte c) eqn:L;[|discriminate].
 assert (Q:Nat.eqb 34 c=false).
 { destruct (Nat.eqb 34 c) eqn:E;[apply eqb_true in E;subst;discriminate|reflexivity]. }
 assert (K:starts cellStyleMarker (c::t)=false).
 { unfold starts. cbn [cellStyleMarker stripStart]. now rewrite Q. }
 cbn [findText]. now rewrite K,IH.
Qed.
Lemma language_face lang :
 let attrs:=(rawASCII "lang",lang)::[(rawASCII "style",([]:Text))] in
 cellFace (FenceProgram.token lang)=HtmlFace "code" "code" attrs (authorStyles attrs).
Proof.
 unfold cellFace. rewrite no_style by (apply language_valid;exact (proj2 (any_language lang))).
 assert (L:forall name:Text,firstn (length name) name=name) by
    (induction name;[reflexivity|];cbn;now rewrite IHname).
 assert (D:forall name:Text,skipn (length name+length cellStyleMarker) name=[]) by
    (induction name;[reflexivity|exact IHname]).
 rewrite D,L. unfold FenceProgram.token. now rewrite (every_atom _ name_unit).
Qed.
Theorem field_display refs head col align i lang text :
 let field:=ownedField refs head col align i (writeField lang text) in
 let attrs:=(rawASCII "lang",lang)::[(rawASCII "style",([]:Text))] in
 displayed field=[inkOf 0 [HtmlFace "code" "code" attrs (authorStyles attrs)] (CodeRun text)] /\
 inCode field=true /\ inGrid field=true /\ invalidInline field=false.
Proof.
 unfold ownedField,writeField. rewrite (proj1 (every_native_code_field lang text false false)).
 rewrite language_face. unfold codePayload. rewrite (every_atom _ cell_unit). repeat split.
Qed.
Print Assumptions field_display.
