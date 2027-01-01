(* A balanced stack can still lose a payload or attach it to the wrong
   link. Check every decoded unit, including objects and their enclosing
   styles in innermost-first order. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations StringEditor NativeEdit Rank Balance Bridge ScopeBoundaries
 SourceLex SourceMarkup SourceLayers AuthoringProgram LinkLabel StyledWireProgram
 HtmlFields HtmlBoundary HtmlSequence AnchorUnit AnchorObjects AnchorStream
 AnchorGuard CodeSpanProgram CodeStream StyleFrames.
Require AnchorSeries.
Open Scope md_scope.
Definition Ink:=(list Style*Value)%type.
Definition tagged (styles:list Style) values:list Ink :=
 map (fun v=>(styles,v)) values.
Fixpoint output (rs:list Run) :list Ink:=
 match rs with
 | []=>[]
 | r::t=>output t++tagged (marks r) (readValue (tokenAt [] (object r))) end.
Definition names stack:=map styleAtOpen stack.
Definition html s:=match s with MarkdownMark _ _=>False|_=>True end.
Fixpoint clean stack:Prop:=match stack with
 | []=>True | h::t=>html (styleAtOpen h) /\ clean t end.
Lemma stack_exact stack op:clean stack ->inherited op stack=names stack.
Proof.
 induction stack as [|h t IH];[reflexivity|].
 intros [H T]. unfold names. cbn [map inherited]. unfold names in IH.
 rewrite IH by assumption. unfold html in H. unfold objectStyle. destruct (styleAtOpen h);try contradiction;destruct op;try reflexivity;now destruct display.
Qed.

Definition Renders ts (expected_:list Style->list Ink) :=
 forall u st tail,clean (held st) ->exists last,
 scanTokens u st (ts++tail)=scanTokens u last tail /\
 held last=held st /\ faults last=faults st /\
 output (ink last)=output (ink st)++expected_ (names (held st)).
Lemma empty:Renders [] (fun _=>[]).
Proof. intros u st tail H. exists st. now rewrite append_nil. Qed.
Lemma chain a b left right :Renders a left ->Renders b right ->
 Renders (a++b) (fun stack=>left stack++right stack).
Proof.
 intros A B u st tail H.
 destruct (A u st (b++tail) H) as [m [E [K [F V]]]].
 destruct (B u m tail ltac:(now rewrite K)) as [n [X [Y [Z W]]]].
 exists n. rewrite <-app_assoc,E,X,Y,K,Z,F,W,V,app_assoc. repeat split. now rewrite K.
Qed.
Lemma scope start finish face_ name ts content :
 html face_ ->
 (forall h i,closeStyle name (pending face_ i::h)=true) ->
 Renders ts content ->
 Renders (tokenAt start (StartStyle face_)::ts++[tokenAt finish (StopStyle name)])
   (fun stack=>content (face_::stack)).
Proof.
 intros F C P u [i s f e o] tail G.
 set (opened:=state (i+breaks start) (pending face_ i::s) f (connect i (i+breaks start) e) o).
 assert (K:clean (held opened)) by exact (conj F G).
 destruct (P u opened (tokenAt finish (StopStyle name)::tail) K) as [[j h g z out] [M [H [Q R]]]].
 cbn [opened held faults ink] in H,Q,R. subst h g.
 set (last:=state j (pending face_ i::s) f z out).
 exists (step u (tokenAt finish (StopStyle name)) tail last). split.
 - cbn [app scanTokens]. rewrite <-app_assoc. cbn [app]. exact M.
 - unfold last. cbn [step slice instruction]. rewrite C. split;[reflexivity|]. split;[reflexivity|exact R].
Qed.
Lemma atomic raw op : passive op ->
 Renders [tokenAt raw op] (fun stack=>tagged stack (readValue (tokenAt raw op))).
Proof.
 intros H u [i s f e o] tail Q. cbn [held] in Q.
 exists (step u (tokenAt raw op) tail (state i s f e o)).
 split;[reflexivity|]. destruct op;try contradiction;
 cbn [step slice instruction held ink faults pushText output];rewrite stack_exact by assumption;
 repeat split.
Qed.

Lemma hidden u op:passive op ->readValue (tokenAt u op)=[] ->
 Renders [tokenAt u op] (fun _=>[]).
Proof.
 intros P E. pose proof (atomic u op P) as R. rewrite E in R. exact R.
Qed.
Lemma text_units refs s:
 Renders (expandLabel refs (labelTokens s)) (fun styles=>tagged styles (map Literal s)).
Proof.
 induction s as [|c t IH];[exact empty|].
 exact (chain _ _ _ _ (atomic (labelUnit c) (TextRun [c]) I) IH).
Qed.
(* A link expands its label once. The very same protected units
   in an ordinary row go through expandLabel at the top level. *)
Definition pass refs top ts:=if top:bool then expandLabel refs ts else ts.
Lemma passive_head refs top raw action ts:passive action ->
 pass refs top (tokenAt raw action::ts)=tokenAt raw action::pass refs top ts.
Proof. destruct top,action;cbn;tauto. Qed.
Lemma protected_units refs top es:forall fuel prior,length (assemble es)<=fuel ->
 Renders (pass refs top (lex fuel refs prior (assemble es))) (fun styles=>tagged styles (map expected es)).
Proof.
 induction es as [|e xs IH];intros fuel prior H;[destruct fuel,top;exact empty|].
 destruct (raw_item refs prior e (assemble xs) (proj1 (safe_sequence xs)))
     as [N [action [E K]]].
 pose proof (atomic (piece e) action (@StyleFrames.single _ _ _ K)) as A.
 rewrite K in A. cbn [assemble] in H |- *. unfold stitch in H |- *.
 destruct (joins (piece e) (assemble xs)) eqn:J.
 - destruct fuel as [|n];[destruct (piece e);[contradiction|inversion H]|].
   rewrite (@take_one _ _ n _ _ _ N E).
   pose proof (@remaining _ _ _ N H) as R. destruct n as [|n];[inversion R|].
   rewrite (@take_one _ _ n separator (assemble xs) comment ltac:(discriminate) (silent _ _ _)).
   rewrite (passive_head _ _ _ _ _ (@StyleFrames.single _ _ _ K)),(passive_head _ _ _ comment _ I).
   apply (chain _ _ _ _ A). apply (chain _ _ _ _ (hidden separator comment I eq_refl)).
   apply IH. exact (@remaining separator _ n ltac:(discriminate) R).
 - destruct fuel as [|n];[destruct (piece e);[contradiction|inversion H]|].
   rewrite (@take_one _ _ n _ _ _ N E).
   rewrite (passive_head _ _ _ _ _ (@StyleFrames.single _ _ _ K)).
   apply (chain _ _ _ _ A),IH. exact (@remaining _ _ _ N H).
Qed.

Lemma link_units refs es:forall fuel prior,length (assemble es)<=fuel ->
 Renders (lex fuel refs prior (assemble es)) (fun styles=>tagged styles (map expected es)).
Proof. exact (protected_units refs false es). Qed.
Theorem mixed_row refs es :
 let final:=inspect refs (assemble es) in
 held final=[] /\ faults final=[] /\ output (ink final)=tagged [] (map expected es).
Proof.
 destruct (protected_units refs true es _ None (le_n _)
    (countIf (Nat.eqb 95) (assemble es)) initial [] I) as [last [E [H [F V]]]].
 rewrite append_nil in E. unfold inspect,tokens. cbv zeta.
 unfold pass in E. cbv iota in E.
 rewrite E. exact (conj H (conj F V)).
Qed.
Print Assumptions mixed_row.

Fixpoint requested f styles :list Ink:=
 match f with
 | StyledText css s=>tagged (face "span" (styleAttrs (sheet css))::styles) (map Literal s)
 | StyledLink url title css s=>
   tagged (face "a" (linkAttrs url title (sheet css))::styles) (map Literal s)
 | OrdinaryLink l=>tagged (Hyperlink false (AnchorSeries.path l) (AnchorSeries.title l)::styles)
    (map expected (AnchorSeries.items l))
 | Nested css inner=>requested inner (face "span" (styleAttrs (sheet css))::styles)
 | Join a b=>requested a styles++requested b styles
 | Empty=>[] end.
Theorem all_fragments refs f :
 Renders (expandLabel refs (expectedTokens f)) (requested f).
Proof.
 induction f as [css s|url title css s|l|css f IH|a A b B|];cbn [expectedTokens styling expandLabel instruction].
 - rewrite expand_concat. cbn [expandLabel instruction]. refine (scope _ _ _ _ _ _ _ _ (text_units refs s));[exact I|reflexivity].
 - rewrite expand_concat. cbn [expandLabel instruction]. refine (scope _ _ _ _ _ _ _ _ (text_units refs s));[exact I|reflexivity].
 - refine (scope _ _ _ _ _ _ _ _ (link_units refs (AnchorSeries.items l) _ None (le_n _)));[exact I|reflexivity].
 - rewrite expand_concat. cbn [expandLabel instruction]. refine (scope _ _ _ _ _ _ _ _ IH);[exact I|reflexivity].
 - rewrite expand_concat. exact (chain _ _ _ _ A B).
 - exact empty.
Qed.
Theorem exact_styles refs f :
 let final:=inspect refs (wire f) in
 held final=[] /\ faults final=[] /\ output (ink final)=requested f [].
Proof.
 unfold inspect. rewrite whole_format. cbn zeta.
 destruct (all_fragments refs f (countIf (Nat.eqb 95) (wire f)) initial [] I)
  as [last [E [H [F V]]]]. rewrite append_nil in E. rewrite E. exact (conj H (conj F V)).
Qed.
Print Assumptions exact_styles.
