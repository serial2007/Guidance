(* Compose the actual wire with fresh tokenization. Length is a fuel
   bound, never a hint about the location or kind of the next delimiter. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations StringEditor NativeEdit Rank Balance Bridge
 SourceLex SourceMarkup ScopeNative Scopes AuthoringProgram LinkLabel
 LinkWireProgram StyledWireProgram HtmlFields HtmlBoundary AnchorFrame AnchorUnit
 AnchorObjects AnchorStream AnchorGuard AnchorWireProgram CodeStream SourceLayers.
Require ImageTarget ScopeBoundaries.
Open Scope md_scope.
Set Implicit Arguments.

Lemma field_restart acc s : closedCss acc=true -> closedCss s=true ->
 closedCss ((match acc with []=>[]|_=>acc++[59] end)++s)=true.
Proof.
 destruct acc as [|c t];[auto|]. unfold closedCss. rewrite <-app_assoc,Scopes.css_join.
 destruct (cssRun (Plain [] 0) (c::t)) as [[|x st] [|q]| |[|x st]| |];try discriminate;auto.
Qed.
Lemma accumulator fields : forall acc,closedCss acc=true -> closedCss (appendCss acc fields)=true.
Proof.
 induction fields as [|f fs IH];intros acc A;[exact A|]. cbn [appendCss].
 apply IH. destruct (closedCss f) eqn:F;[exact (field_restart acc f A F)|exact A].
Qed.
Lemma safe_declarations fields : closedCss (StyledWireProgram.declarations fields)=true.
Proof. apply accumulator. reflexivity. Qed.
Lemma keep_declaration s : closedCss s=true -> StyledWireProgram.declarations [s]=s.
Proof. intro C. unfold StyledWireProgram.declarations. cbn [appendCss]. now rewrite C. Qed.
Lemma malformed acc s tail: closedCss s=false -> appendCss acc (s::tail)=appendCss acc tail.
Proof. intro C. cbn [appendCss]. now rewrite C. Qed.

Definition Matches (w:Text) (ts:list Token) :=
 forall refs prior rest n, length (w++rest)<=n ->
 exists k p, length rest<=k /\ lex n refs prior (w++rest)=ts++lex k refs p rest.
Lemma atom raw action :
 raw<>[] -> (forall refs prev rest,
 nextToken refs prev (raw++rest)=take (length raw) action) ->
 Matches raw [tokenAt raw action].
Proof.
 intros N H refs prior rest [|n] B.
 - destruct raw;[contradiction|inversion B].
 - rewrite (@take_one refs prior n raw rest action N (H _ _ _)).
   eexists n,_. split;[exact (@remaining _ _ _ N B)|reflexivity].
Qed.
Lemma sequence l a r b : Matches l a -> Matches r b -> Matches (l++r) (a++b).
Proof.
 intros A B refs p rest n H. rewrite <-app_assoc in H |- *.
 destruct (A refs p _ _ H) as [k [q [L E]]]. destruct (B refs q _ _ L) as [m [v [M F]]].
 exists m,v. rewrite E,F,app_assoc. auto.
Qed.
Lemma empty : Matches [] [].
Proof. intros refs prior rest n B. now exists n,prior. Qed.
Lemma exact_stream w ts : Matches w ts -> forall refs, tokens refs w=ts.
Proof.
 intros C refs. unfold tokens.
 destruct (C refs None [] (length w) ltac:(rewrite ScopeBoundaries.append_nil;apply le_n))
     as [n [prev [_ Q]]].
 rewrite ScopeBoundaries.append_nil in Q. rewrite Q. destruct n;apply ScopeBoundaries.append_nil.
Qed.
Fixpoint labelTokens (s:Text):list Token :=
 match s with []=>[]|c::t=>tokenAt (labelUnit c) (TextRun [c])::labelTokens t end.
Lemma unit_open c : noOpen (labelUnit c).
Proof. exact (proj1 (flat_label _ (unit_frame c))). Qed.
Lemma text_then s stop ts : stop<>[] -> noOpen stop -> Matches stop ts ->
 Matches (writeLabel s++stop) (labelTokens s++ts).
Proof.
 intros N0 O M. induction s as [|c t IH];[exact M|].
 cbn [writeLabel labelTokens app]. rewrite <-app_assoc.
 intros refs prior rest [|n] H;rewrite <-app_assoc in H |- *.
 - pose proof (enough c) as N. destruct (labelUnit c);[contradiction|inversion H].
 - assert (A:noOpen (writeLabel t++stop)).
   { destruct t as [|x t];[exact O|]. cbn [writeLabel]. rewrite <-app_assoc.
     pose proof (unit_open x) as P. pose proof (enough x) as N. destruct (labelUnit x);[contradiction|exact P]. }
   assert (B:noOpen ((writeLabel t++stop)++rest)).
   { destruct (writeLabel t++stop) as [|x xs] eqn:E;[|exact A].
     destruct t as [|x t];[|cbn [writeLabel] in E;pose proof (enough x) as N;destruct (labelUnit x);[contradiction|discriminate]].
     cbn [writeLabel app] in E. subst stop;contradiction. }
   rewrite (@take_one refs prior n _ _ _ (enough c) (encoded_unit refs prior c _ B)).
   destruct (IH refs (Some (MathProgram.peek (reverseText (labelUnit c)))) rest n
                  (@remaining _ _ _ (enough c) H)) as [k [p [D E]]].
   exists k,p. rewrite E. auto.
Qed.
Require AnchorSeries.
Definition sheet:=StyledWireProgram.declarations.
Inductive Fragment :=
 | StyledText (css:list Text) (payload:Text)
 | StyledLink (url title:Text) (css:list Text) (payload:Text)
 | OrdinaryLink (link:AnchorSeries.Link)
 | Nested (css:list Text) (inside:Fragment)
 | Join (l r:Fragment)
 | Empty.
Fixpoint wire f :=
 match f with
 | StyledText css s=>spanOpen (sheet css)++writeLabel s++spanEnd
 | StyledLink url title css s=>styledAnchor url title (sheet css) s
 | OrdinaryLink l=>AnchorSeries.raw l
 | Nested css inner=>spanOpen (sheet css)++wire inner++spanEnd
 | Join a b=>wire a++wire b
 | Empty=>[] end.
Definition styling css ts :=
 tokenAt (spanOpen (sheet css)) (StartStyle (face "span" (styleAttrs (sheet css))))::
 ts++[tokenAt spanEnd (StopStyle "span")].
Fixpoint expectedTokens f :=
 match f with
 | StyledText css s=>styling css (labelTokens s)
 | StyledLink url title css s=>
    tokenAt (anchorOpen url title (sheet css))
       (StartStyle (face "a" (linkAttrs url title (sheet css))))::
    labelTokens s++[tokenAt anchorEnd (StopStyle "a")]
 | OrdinaryLink l=>[tokenAt (AnchorSeries.raw l)
    (LinkText (assemble (AnchorSeries.items l)) (AnchorSeries.path l) (AnchorSeries.title l))]
 | Nested css inner=>styling css (expectedTokens inner)
 | Join a b=>expectedTokens a++expectedTokens b
 | Empty=>[] end.
Lemma span_start css :
 Matches (spanOpen (sheet css)) [tokenAt (spanOpen (sheet css))
          (StartStyle (face "span" (styleAttrs (sheet css))))].
Proof. apply atom;[discriminate|intros;apply read_span,safe_declarations]. Qed.
Lemma span_stop : Matches spanEnd [tokenAt spanEnd (StopStyle "span")].
Proof. apply atom;[discriminate|apply close_span]. Qed.
Theorem format_chain f : Matches (wire f) (expectedTokens f).
Proof.
 induction f as [css s|url title css s|l|css f IH|a A b B|];cbn [wire expectedTokens].
 - exact (sequence (span_start css) (@text_then s spanEnd [tokenAt spanEnd (StopStyle "span")] ltac:(discriminate) eq_refl span_stop)).
 - unfold styledAnchor. refine (sequence (a:=[tokenAt (anchorOpen url title (sheet css))
    (StartStyle (face "a" (linkAttrs url title (sheet css))))]) _
    (@text_then s anchorEnd [tokenAt anchorEnd (StopStyle "a")] ltac:(discriminate)
      eq_refl (@atom anchorEnd (StopStyle "a") ltac:(discriminate) close_anchor))).
   apply atom;[discriminate|intros;apply read_anchor,safe_declarations].
 - apply atom;[apply AnchorSeries.raw_nonempty|intros;apply AnchorSeries.one].
 - exact (sequence (span_start css) (sequence IH span_stop)).
 - exact (sequence A B).
 - exact empty.
Qed.
Theorem whole_format f refs : tokens refs (wire f)=expectedTokens f.
Proof. exact (exact_stream (format_chain f) refs). Qed.
Theorem splice_format a b old fresh refs :
 let stored:=wire a++wire old++wire b in
 let updated:=splice stored (length (wire a)) (length (wire old)) (wire fresh) in
 tokens refs updated=expectedTokens a++expectedTokens fresh++expectedTokens b /\
 splice updated (length (wire a)) (length (wire fresh)) (wire old)=stored.
Proof.
 intros stored updated. unfold updated,stored. rewrite write_exact,write_exact.
 split;[exact (whole_format (Join a (Join fresh b)) refs)|reflexivity].
Qed.
Print Assumptions safe_declarations.
Print Assumptions whole_format.
Print Assumptions splice_format.
