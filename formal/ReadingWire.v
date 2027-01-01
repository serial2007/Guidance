(* Decode complete emitted ruby elements. The stop is found by the
   scanner, not supplied by the writer. A label cannot introduce a tag
   through Markdown, CSS, an entity name, the URL or the tooltip. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations StringEditor Rank NativeEdit Restriction
 SourceLex MathProgram SourceMarkup InlineScope ImageLabel ImageLabelProgram
 LinkWireProgram AttributeNumber AuthoringProgram StyledWireProgram HtmlFields
 HtmlSequence ReadingKernel ReadingProgram ReadingPayload ReadingFrames.
Require ScopeBoundaries EmphasisProgram FenceLexer.
Set Implicit Arguments.
Open Scope md_scope.
Definition clear s:=forall tail n,findText rt tail=Some n ->
 findText rt (s++tail)=Some (length s+n).
Lemma join l r:clear l -> clear r -> clear (l++r).
Proof.
 intros L R t n E. rewrite <-app_assoc,length_app,<-assoc. now apply L,R.
Qed.
Lemma free:clear [].
Proof. intros t n H;exact H. Qed.
Lemma letter c s : c<>60 -> clear s -> clear (c::s).
Proof.
 intros N K t n E. cbn [length app findText]. rewrite (K _ _ E).
 assert (H:starts rt (c::s++t)=false).
 { unfold starts. cbn [rt InlineProgram.stripStart].
   destruct (Nat.eqb 60 c) eqn:D;[apply eqb_true in D;congruence|reflexivity]. }
 now rewrite H.
Qed.
Lemma tag c s : c<>114 -> clear (c::s) -> clear (60::c::s).
Proof.
 intros N K t n E.
 change ((if starts rt (60::c::s++t) then Some 0 else bump 1 (findText rt ((c::s)++t)))=
    Some (S (length (c::s)+n))).
 rewrite (K _ _ E). unfold starts. cbn [rt InlineProgram.stripStart].
 destruct (Nat.eqb 114 c) eqn:D;[apply eqb_true in D;congruence|reflexivity].
Qed.
Ltac characters:=repeat first [apply free|apply letter;[discriminate|]|apply tag;[discriminate|]].
Lemma label_clean s:clear (writeLabel s).
Proof.
 induction s as [|c t IH];[exact free|]. cbn [writeLabel]. apply join;[|exact IH].
 unfold labelUnit. repeat match goal with
 | |- context [if Nat.eqb c ?d then _ else _] =>
   let E:=fresh "E" in destruct (Nat.eqb c d) eqn:E;[characters|] end.
 apply letter;[intro;subst;discriminate|exact free].
Qed.
Lemma attribute_clean mode s:clear (attribute mode false s).
Proof.
 unfold attribute. induction s as [|c t IH];[exact free|].
 cbn [flat_map]. apply join;[|exact IH]. unfold attrUnit.
 destruct (quoteAttribute c mode false) eqn:E.
 - destruct (quoted_atom c mode false E) as [ds [P [D _]]]. rewrite P.
   apply join;[characters|]. apply join;[|characters].
   clear -D. induction ds as [|h ds IH];[exact free|].
   destruct D as [H T]. apply letter;[intro;subst;discriminate|now apply IH].
 - apply letter;[|exact free]. intro;subst. now destruct mode.
Qed.
Lemma span_clean css:clear (spanOpen css).
Proof. unfold spanOpen,cssValue. apply join;[characters|]. apply join;[apply attribute_clean|characters]. Qed.
Lemma link_clean url title css:clear (anchorOpen url title css).
Proof.
 unfold anchorOpen,cssValue. repeat apply join;try apply attribute_clean;try characters.
 destruct title;[exact free|]. cbn [captionPart]. apply join;[characters|]. apply join;[apply attribute_clean|characters].
Qed.
Inductive Base : Text -> Prop :=
| empty : Base []
| text s : Base (writeLabel s)
| anchor url title css s : Base (styledAnchor url title css s)
| wrapper css x : Base x -> Base (spanOpen css++x++spanEnd)
| add x y : Base x -> Base y -> Base (x++y).
Theorem no_earlier_base s:Base s -> clear s.
Proof.
 intro H. induction H;[exact free|apply label_clean| | |now apply join].
 - unfold styledAnchor. apply join;[apply link_clean|]. apply join;[apply label_clean|].
   unfold anchorEnd;characters.
 - apply join;[apply span_clean|]. apply join;[assumption|unfold spanEnd;characters].
Qed.
Definition readInside s :=
 match findText rt s with
 | None=>None
 | Some n=>let rest:=skipn (n+length rt) s in
   match findUnquoted 62 0 rest with
   | None=>None
   | Some k=>let attrs:=attributesOf (S k) (firstn k rest) in
             let '(reading,post):=readNote (skipn (S k) rest) in
             match InlineProgram.stripStart closing post with
             | None=>None
             | Some after=>Some (hint (firstn n s) reading (getName "style" attrs),after) end
   end end.
Definition reopen s:=
 match InlineProgram.stripStart opening s with Some content=>readInside content |None=>None end.
Lemma cutAfter (s t:Text):skipn (S (length s)) (s++62::t)=t.
Proof. induction s;[reflexivity|exact IHs]. Qed.
Lemma dropTag (s t u:Text):skipn (length s+length t) (s++t++u)=u.
Proof. rewrite app_assoc,<-length_app. apply drop_prefix. Qed.
Theorem read_ruby b s c after : Base b ->
 reopen (ruby (hint b s c)++after)=
 Some (hint b s (StyledWireProgram.declarations [c]),after).
Proof.
 intro B. unfold reopen,ruby. cbn [visible note css]. rewrite <-!app_assoc,consume_prefix.
 pose proof (no_earlier_base B) as H. unfold clear in H. unfold readInside. rewrite (H (rt++_) 0 eq_refl),<-plus_n_O,keep_prefix,dropTag.
 destruct c as [|x t].
 - change ((let '(r,post):=readNote (writeLabel s++closing++after) in
      match InlineProgram.stripStart closing post with
      | Some z=>Some (hint b r [],z) | None=>None end)=Some (hint b s [],after)).
   now rewrite entire_note,consume_prefix.
 - change (greater++writeLabel s++closing++after) with (62::(writeLabel s++closing++after)). rewrite (style_end _ (writeLabel s++closing++after)).
   change (greater++writeLabel s++closing++after) with (62::(writeLabel s++closing++after)). rewrite keep_prefix,attrs_style,cutAfter,entire_note,consume_prefix. reflexivity.
Qed.
Print Assumptions read_ruby.
