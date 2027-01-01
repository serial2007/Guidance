(* CodeCell::separator accepts at most one style marker. A quote in
   either data field therefore cannot become a second marker. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Restriction ScopeBoundaries
 SourceLex SourceMarkup InlineProgram InlineScope FenceProgram FenceLexer CodeCell
 SourceLayers CodeField ImageLabelProgram ImageLabel AttributeNumber LinkWireProgram AttributeCodec.
Open Scope md_scope.
Set Implicit Arguments.
Lemma digit_byte d : SourceLex.digit d=true -> languageByte d=true.
Proof. do 58 (destruct d;[try discriminate;reflexivity|]). discriminate. Qed.
Lemma digits_accepted s tail : digits s -> admitted languageByte tail=true ->
 admitted languageByte (s++tail)=true.
Proof.
 induction s as [|x s IH];[auto|]. intros [K M] H. cbn [app admitted].
 rewrite (digit_byte x K). exact (IH M H).
Qed.
Lemma css_accepted s:admitted languageByte (attribute true false s)=true.
Proof.
 induction s as [|x s IH];[reflexivity|]. unfold attribute in *.
 cbn [flat_map]. unfold attrUnit at 1. destruct (quoteAttribute _ _ _) eqn:E.
 - destruct (quoted_atom x true false E) as [ds [T [D _]]].
   rewrite T. cbn [app]. rewrite <-app_assoc.
   change (admitted languageByte (ds++59::flat_map (attrUnit true false) s)=true).
   apply digits_accepted;[exact D|exact IH].
 - assert (K:languageByte x=true).
   { unfold languageByte. repeat match goal with
      |- context [Nat.eqb x ?n]=>let H:=fresh in destruct (Nat.eqb x n) eqn:H;
      [apply eqb_true in H;subst;discriminate|] end. reflexivity. }
   cbn [admitted app]. now rewrite K.
Qed.
Lemma attr_close css data : admitted languageByte css=true -> admitted bodyByte data=true ->
 scanAttribute (css++34::62::data)=Some (css,data).
Proof.
 induction css as [|c t IH];intros A B.
 - change ((if admitted bodyByte data then Some (([]:Text),data) else None)=Some ([],data)).
   now rewrite B.
 - cbn [admitted] in A. destruct (languageByte c) eqn:K;[|discriminate].
   cbn [app scanAttribute]. destruct (Nat.eqb c 34) eqn:Q.
   + apply eqb_true in Q. subst c. discriminate.
   + now rewrite K,(IH A B).
Qed.
Lemma read_style name css data :
 admitted languageByte name=true -> admitted languageByte css=true -> admitted bodyByte data=true ->
 scanName ((name++cellStyleMarker++css)++34::62::data)=Some (name++cellStyleMarker++css,data).
Proof.
 induction name as [|c t IH];intros N A B.
 - rewrite <-!app_assoc. change (match scanAttribute (css++34::62::data) with Some (k,b)=>Some (cellStyleMarker++k,b)|None=>None end=Some (cellStyleMarker++css,data)). now rewrite (attr_close css data A B).
 - cbn [admitted] in N. destruct (languageByte c) eqn:K;[|discriminate].
   cbn [app scanName]. destruct (Nat.eqb c 34) eqn:Q.
   + apply eqb_true in Q. subst c. discriminate.
   + now rewrite K,(IH N A B).
Qed.
Definition styledName lang css :=
 FenceProgram.token lang++cellStyleMarker++attribute true false css.
Definition styledField lang css data :=
 match css with []=>writeField lang data | _=>serialized (styledName lang css) (codePayload data) end.
Lemma marked_read lang css data :
 codeCell (serialized (styledName lang css) (codePayload data))=Some (styledName lang css,codePayload data).
Proof.
 unfold codeCell,serialized. rewrite consume_prefix.
 destruct (consume_suffix (styledName lang css++34::62::codePayload data) codeClosing) as [E F].
 cbn zeta. rewrite E,F. apply read_style;[apply language_valid,any_language|apply css_accepted|apply body_valid].
Qed.
Lemma marker_position lang tail : admitted languageByte lang=true ->
 findText cellStyleMarker (lang++cellStyleMarker++tail)=Some (length lang).
Proof.
 induction lang as [|c t IH];intros A;[reflexivity|].
 cbn [admitted] in A. destruct (languageByte c) eqn:K;[|discriminate].
 assert (S:starts cellStyleMarker (c::t++cellStyleMarker++tail)=false).
 { unfold starts. cbn [cellStyleMarker stripStart]. destruct (Nat.eqb 34 c) eqn:E;
   [apply eqb_true in E;subst;discriminate|reflexivity]. }
 cbn [app findText length]. now rewrite S,IH.
Qed.
Lemma marked_face lang css :
 let attrs:=(rawASCII "lang",lang)::[(rawASCII "style",css)] in
 cellFace (styledName lang css)=HtmlFace "code" "code" attrs (authorStyles attrs).
Proof.
 unfold cellFace,styledName. rewrite marker_position by (apply language_valid,any_language).
 rewrite keep_prefix,app_assoc,<-length_app,drop_prefix,attribute_round_trip.
 unfold FenceProgram.token. now rewrite (every_atom _ name_unit).
Qed.
Theorem all_styles refs head col align i lang css text :
 let field:=ownedField refs head col align i (styledField lang css text) in
 let attrs:=(rawASCII "lang",lang)::[(rawASCII "style",css)] in
 displayed field=[inkOf 0 [HtmlFace "code" "code" attrs (authorStyles attrs)] (CodeRun text)] /\
 inCode field=true /\ inGrid field=true /\ invalidInline field=false.
Proof.
 destruct css;[exact (field_display refs head col align i lang text)|].
 unfold ownedField. cbn [styledField]. rewrite marked_read,marked_face.
 unfold codePayload. rewrite (every_atom _ cell_unit). repeat split.
Qed.
Print Assumptions all_styles.
