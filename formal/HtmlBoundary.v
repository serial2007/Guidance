(* The scanner must stop after the emitted attributes, for every suffix.
   Delimiter-like characters inside those values have no lexical role. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Restriction SourceLex SourceMarkup MathProgram
 ScopeNative LinkWireProgram StyledWireProgram HtmlFields ImageTarget.
Open Scope md_scope.
Definition face name attrs:=HtmlFace name (rawFace name) attrs (authorStyles attrs).
Definition html (name:Text) fields := 60::name++fields++[62].
Lemma span_wire css : spanOpen css=html "span" (styled css).
Proof.
 unfold spanOpen,html,styled,field,cssValue. change
 (60::115::112::97::110::32::115::116::121::108::101::61::34::attribute true false css++34::62::[]=
  60::115::112::97::110::32::115::116::121::108::101::61::34::(attribute true false css++[34])++[62]).
 now rewrite <-app_assoc.
Qed.
Lemma link_wire url title css : anchorOpen url title css=html "a" (named url title css).
Proof.
 unfold anchorOpen,html,named,styled,field,cssValue.
 change (60::97::32::104::114::101::102::61::34::attribute false false url++
     [34]++captionPart title++32::115::116::121::108::101::61::34::attribute true false css++34::62::[]=
  60::97::((32::104::114::101::102::61::34::attribute false false url++[34])++
    captionPart title++32::115::116::121::108::101::61::34::attribute true false css++[34])++[62]).
 rewrite <-!app_assoc. cbn [app]. now rewrite <-!app_assoc.
Qed.

Lemma not_slash x t : white x=false -> slashEnd (32::x::t++[34])=false.
Proof.
 intro X. unfold slashEnd. change (trim (32::x::t++[34])) with (trim (x::t++[34])).
 rewrite keep_quoted by assumption. change (headIs (Nat.eqb 47) (reverseText ((x::t)++[34]))=false).
 now rewrite back_join.
Qed.
Lemma span_not_slash css : slashEnd (styled css)=false.
Proof.
 change (slashEnd (32::115::(116::121::108::101::61::34::attribute true false css)++[34])=false).
 now apply not_slash.
Qed.
Lemma link_not_slash url title css : slashEnd (named url title css)=false.
Proof.
 change (slashEnd ((32::104::114::101::102::61::34::attribute false false url++[34])++
    captionPart title++(32::115::116::121::108::101::61::34::attribute true false css)++[34])=false).
 rewrite !app_assoc. exact (not_slash 104 (((114::101::102::61::34::attribute false false url++[34])++captionPart title)++(32::115::116::121::108::101::61::34::attribute true false css)) eq_refl).
Qed.

Definition ordinary (name:Text) :=
 tagAllowed name=true /\ same name "style"=false /\ same name "br"=false /\ same name "img"=false /\
 forall tail, headIs (Nat.eqb 47) (name++32::tail)=false /\
 lowerText name=name /\ dropWhile htmlName (name++32::tail)=32::tail /\
 rawOwner (lowerText (60::name++32::tail)) NativeSyntax.rawTokens=None.
Lemma span_tag : ordinary "span".
Proof. repeat split. Qed.
Lemma link_tag : ordinary "a".
Proof. repeat split. Qed.

Lemma open_element refs prior name fields attrs rest :
 ordinary name -> headIs (Nat.eqb 32) fields=true ->
 findUnquoted 62 0 (fields++62::rest)=Some (length fields) ->
 attributesOf (length fields) fields=attrs ->
 closedCss (getName "style" attrs)=true -> slashEnd fields=false ->
 nextToken refs prior (html name fields++rest)=
 take (length (html name fields)) (StartStyle (face name attrs)).
Proof.
 intros [N [S [B [I P]]]] H F A C E.
 destruct fields as [|x xs];[discriminate|]. cbn [headIs] in H. apply eqb_true in H. subst x.
 set (t:=xs++62::rest). destruct (P t) as [O [L [D R]]].
 assert (X:prefixWhile htmlName (name++32::t)=name).
 { unfold prefixWhile. now rewrite D,length_app,cancel_end,keep_prefix. }
 assert (Y:html name (32::xs)++rest=60::name++32::t).
 { unfold html,t. cbn [app]. rewrite <-!app_assoc. cbn [app]. now rewrite <-app_assoc. }
 rewrite Y. change (asHtml (name++32::t)=take (length (html name (32::xs))) (StartStyle (face name attrs))).
 unfold asHtml. rewrite R. unfold readTag. rewrite O. cbn beta iota zeta.
 rewrite X,L,D,N. change (tagBoundary (32::t)) with true. cbn beta iota zeta.
 change (32::t) with ((32::xs)++62::rest). rewrite F,keep_prefix,A,C,S,B,I,E.
 unfold face. cbn [negb andb]. f_equal. unfold html. cbn [length]. rewrite !length_app.
 cbn [length]. rewrite <-!plus_n_Sm,<-!plus_n_O. now rewrite <-plus_n_Sm.
Qed.

Theorem read_span refs prior css rest : closedCss css=true ->
 nextToken refs prior (spanOpen css++rest)=
 take (length (spanOpen css)) (StartStyle (face "span" (styleAttrs css))).
Proof.
 intro C. rewrite span_wire.
 apply open_element;[apply span_tag|reflexivity|apply style_end|apply attrs_style|exact C|apply span_not_slash].
Qed.
Theorem read_anchor refs prior url title css rest : closedCss css=true ->
 nextToken refs prior (anchorOpen url title css++rest)=
 take (length (anchorOpen url title css)) (StartStyle (face "a" (linkAttrs url title css))).
Proof.
 intro C. rewrite link_wire.
 apply open_element;[apply link_tag|reflexivity|apply link_end|apply attrs_link| |apply link_not_slash].
 now destruct title.
Qed.
Lemma close_anchor refs prior rest :
 nextToken refs prior (anchorEnd++rest)=take (length anchorEnd) (StopStyle "a").
Proof.
 change (asHtml (47::97::62::rest)=take 4 (StopStyle "a")).
 assert (A:prefixWhile htmlName (97::62::rest)=[97]).
 { change (prefixWhile htmlName ([97]++62::rest)=[97]).
   unfold prefixWhile. change (dropWhile htmlName ([97]++62::rest)) with (62::rest).
   now rewrite length_app,cancel_end. }
 unfold asHtml. change (rawOwner (lowerText (60::47::97::62::rest)) NativeSyntax.rawTokens) with (@None (Text*Text)).
 unfold readTag. cbn [headIs skipn Nat.eqb]. rewrite A. reflexivity.
Qed.
Lemma close_span refs prior rest :
 nextToken refs prior (spanEnd++rest)=take (length spanEnd) (StopStyle "span").
Proof.
 change (asHtml (47::115::112::97::110::62::rest)=take 7 (StopStyle "span")).
 assert (A:prefixWhile htmlName (115::112::97::110::62::rest)=rawASCII "span").
 { change (prefixWhile htmlName (rawASCII "span"++62::rest)=rawASCII "span").
   unfold prefixWhile. change (dropWhile htmlName (rawASCII "span"++62::rest)) with (62::rest).
   now rewrite length_app,cancel_end,keep_prefix. }
 unfold asHtml. change (rawOwner (lowerText (60::47::115::112::97::110::62::rest)) NativeSyntax.rawTokens)
   with (@None (Text*Text)).
 unfold readTag. cbn [headIs skipn Nat.eqb]. rewrite A. reflexivity.
Qed.
Print Assumptions read_anchor.
Print Assumptions read_span.
