(* Each attribute is encoded as a whole. A decoded brace, quote,
   semicolon or tag-shaped substring never enters the HTML scanner. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Restriction SourceLex SourceMarkup
 MathProgram ScopeNative LinkWireProgram StyledWireProgram AttributeCodec.
Open Scope md_scope.

Lemma quote_step c t : Nat.eqb c 92=false ->
 quoteEnd 34 (c::t)=
 if Nat.eqb 34 c then Some 0 else bump 1 (quoteEnd 34 t).
Proof. do 93 (destruct c;[intro;try discriminate;reflexivity|]). reflexivity. Qed.
Lemma quoted_end mode s : safeWire mode s ->
 forall rest,quoteEnd 34 (s++34::rest)=Some (length s).
Proof.
 induction s as [|c s IH];intros H rest;[reflexivity|].
 destruct H as [[Q [_ [B _]]] T]. cbn [app]. rewrite quote_step,IH by assumption.
 destruct (Nat.eqb 34 c) eqn:E;[apply eqb_true in E;subst;discriminate|reflexivity].
Qed.
Lemma attribute_read mode data rest :
 attrValue (34::attribute mode false data++34::rest)=(attribute mode false data,rest).
Proof.
 cbn [attrValue]. rewrite (quoted_end _ _ (encoded_safe mode false data)).
 assert (K:forall xs:Text,skipn (S (length xs)) (xs++34::rest)=rest)
  by (induction xs;[reflexivity|exact IHxs]).
 now rewrite keep_prefix,K.
Qed.
Lemma quoted_tag mode s : safeWire mode s ->
 forall tail n,findUnquoted 62 0 tail=Some n ->
 findUnquoted 62 34 (s++34::tail)=Some (length s+S n).
Proof.
 induction s as [|c s IH];intros H t n E.
 - change (bump 1 (findUnquoted 62 0 t)=Some (S n)). now rewrite E.
 - destruct H as [[Q [_ [_ [B _]]]] T].
   cbn [app findUnquoted]. unfold LF. rewrite B,Q. rewrite (IH T t _ E). reflexivity.
Qed.
Lemma before_key name rest :
 dropWhile isKey (name++rest)=rest -> prefixWhile isKey (name++rest)=name.
Proof.
 intro E. unfold prefixWhile. rewrite E,length_app,cancel_end. apply keep_prefix.
Qed.
Definition field (name:Text) mode value := 32::name++61::34::attribute mode false value++[34].
Definition styled css := field "style" true css.
Definition named url title css :=
 field "href" false url++captionPart title++styled css.
Lemma caption title :
 captionPart title=match title with []=>[] | _=>field "title" true title end.
Proof. now destruct title. Qed.
Lemma one_field n (name:Text) mode value tail :
 (forall t,name++t<>[] /\ leftTrim (name++t)=name++t) ->
 (forall t,dropWhile isKey (name++61::t)=61::t) ->
 attributesOf (S n) (field name mode value++tail)=
   (lowerText name,value)::attributesOf n tail.
Proof.
 intros L K. unfold field. cbn [app]. rewrite <-!app_assoc.
 set (rest:=34::attribute mode false value++34::tail).
 cbn [app]. rewrite <-app_assoc.
 change (attributesOf (S n) (32::name++61::rest)=(lowerText name,value)::attributesOf n tail).
 destruct (L (61::rest)) as [N T].
 pose proof (before_key name _ (K rest)) as A.
 cbn [attributesOf]. change (leftTrim (32::name++61::rest)) with (leftTrim (name++61::rest)).
 rewrite T,A,K.
 destruct name as [|h u];[specialize (L []);destruct L;contradiction|].
 change (leftTrim (61::rest)) with (61::rest). cbn [app isEmpty].
 change (leftTrim rest) with rest. unfold rest.
 rewrite attribute_read,attribute_round_trip. reflexivity.
Qed.

Definition proper (name:Text) := (forall t,name++t<>[] /\ leftTrim (name++t)=name++t) /\
 (forall t,dropWhile isKey (name++61::t)=61::t) /\
 (forall t n,findUnquoted 62 34 t=Some n ->
  findUnquoted 62 0 (32::name++61::34::t)=Some (S (length name)+2+n)).
Lemma field_end key mode value : proper key ->
 forall rest n, findUnquoted 62 0 rest=Some n ->
 findUnquoted 62 0 (field key mode value++rest)=Some (length (field key mode value)+n).
Proof.
 intros [_ [_ K]] rest n E.
 pose proof (quoted_tag _ _ (encoded_safe mode false value) rest n E) as V.
 unfold field. cbn [app length]. rewrite <-app_assoc. cbn [app].
 rewrite <-app_assoc. cbn [app]. rewrite K with (n:=length (attribute mode false value)+S n) by assumption.
 f_equal. rewrite !length_app. cbn [length]. rewrite length_app. cbn [length].
 now rewrite !StringEditor.assoc,<-!plus_n_Sm,<-!plus_n_O.
Qed.
Lemma href_key : proper "href".
Proof. split;[intros;split;[discriminate|reflexivity]|]. split;[reflexivity|].
 intros t n E. change ((bump 1 (bump 1 (bump 1 (bump 1 (bump 1 (bump 1 (bump 1 (findUnquoted 62 34 t))))))))=Some (7+n)). now rewrite E. Qed.
Lemma title_key : proper "title".
Proof. split;[intros;split;[discriminate|reflexivity]|]. split;[reflexivity|].
 intros t n E. change ((bump 1 (bump 1 (bump 1 (bump 1 (bump 1 (bump 1 (bump 1 (bump 1 (findUnquoted 62 34 t)))))))))=Some (8+n)). now rewrite E. Qed.
Lemma style_key : proper "style".
Proof. split;[intros;split;[discriminate|reflexivity]|]. split;[reflexivity|].
 intros t n E. change ((bump 1 (bump 1 (bump 1 (bump 1 (bump 1 (bump 1 (bump 1 (bump 1 (findUnquoted 62 34 t)))))))))=Some (8+n)). now rewrite E. Qed.

Definition styleAttrs css : Attributes := [(rawASCII "style",css)].
Definition linkAttrs url title css : Attributes :=
 (rawASCII "href",url)::match title with
 | []=>styleAttrs css
 | _=>(rawASCII "title",title)::styleAttrs css end.

Lemma attrs_style n css : attributesOf (S n) (styled css)=styleAttrs css.
Proof.
 pose proof (one_field n "style" true css [] (proj1 style_key) (proj1 (proj2 style_key))) as E.
 rewrite ScopeBoundaries.append_nil in E. unfold styled. rewrite E. now destruct n.
Qed.
Lemma attrs_link n url title css :
 attributesOf (S (S (S n))) (named url title css)=linkAttrs url title css.
Proof.
 unfold named. rewrite one_field by (exact (proj1 href_key)||exact (proj1 (proj2 href_key))).
 rewrite caption. destruct title as [|c t].
 - cbn [app]. now rewrite attrs_style.
 - rewrite one_field by (exact (proj1 title_key)||exact (proj1 (proj2 title_key))).
   now rewrite attrs_style.
Qed.
Lemma style_end css rest : findUnquoted 62 0 (styled css++62::rest)=Some (length (styled css)).
Proof.
 unfold styled. pose proof (field_end "style" true css style_key (62::rest) 0 eq_refl) as E.
 now rewrite <-plus_n_O in E.
Qed.
Lemma link_end url title css rest :
 findUnquoted 62 0 (named url title css++62::rest)=Some (length (named url title css)).
Proof.
 unfold named. rewrite caption,<-!app_assoc.
 rewrite !length_app. destruct title as [|c t].
 - cbn [app length]. now apply field_end;[apply href_key|apply style_end].
 - apply field_end;[apply href_key|]. apply field_end;[apply title_key|apply style_end].
Qed.
