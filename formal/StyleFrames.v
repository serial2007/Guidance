(* Entire fresh token streams, including every expanded link label,
   traverse the production-layer model without leaking an active face.
   No assertion is made about a display font or a Qt paint operation. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rank Balance NativeEdit ScopeBoundaries
 SourceLex SourceMarkup SourceLayers CodeSpanProgram CodeStream AnchorStream
 AnchorObjects HtmlBoundary HtmlSequence StyledWireProgram HtmlFields.
Require AnchorSeries.
Set Implicit Arguments.
Open Scope md_scope.
Definition preserves xs :=
 forall u st tail,exists last,
 scanTokens u st (xs++tail)=scanTokens u last tail /\
 held last=held st /\ faults last=faults st.
Lemma empty_preserves:preserves [].
Proof. intros u st tail. exists st. repeat split. Qed.
Lemma compose a b:preserves a -> preserves b -> preserves (a++b).
Proof.
 intros A B u st tail. destruct (A u st (b++tail)) as [m [P [Q R]]].
 destruct (B u m tail) as [n [V [W Z]]]. exists n.
 now rewrite <-app_assoc,P,V,W,Z,Q,R.
Qed.
Definition passive x:=match x with
 | TextRun _ | Equation _ _ | Picture _ _ _ | CodeRun _ | OpaqueHtml _ _=>True
 | _=>False end.
Lemma data_only raw x:passive x->preserves [tokenAt raw x].
Proof.
 intros A u [i h f e out] tail.
 exists (step u (tokenAt raw x) tail (state i h f e out)).
 split;[reflexivity|]. destruct x;try contradiction;split;reflexivity.
Qed.
Lemma single raw x e :
 readValue (tokenAt raw x)=[expected e] -> passive x.
Proof.
 destruct e as [c|[obj|k s]];destruct x;intro;try exact I;discriminate.
Qed.
Lemma label_steps refs es : forall fuel prior, length (assemble es)<=fuel ->
 preserves (lex fuel refs prior (assemble es)).
Proof.
 induction es as [|e xs IH];intros fuel prior H;[destruct fuel;apply empty_preserves|].
 destruct (raw_item refs prior e (assemble xs) (proj1 (safe_sequence xs)))
     as [N [action [E K]]]. pose proof (data_only (piece e) action (single _ _ _ K)) as A.
 cbn [assemble] in H |- *. unfold stitch in H |- *.
 destruct (joins (piece e) (assemble xs)) eqn:J.
 - destruct fuel as [|n];[destruct (piece e);[contradiction|inversion H]|].
   rewrite (@take_one _ _ n _ _ _ N E).
   pose proof (@remaining _ _ _ N H) as R. destruct n as [|n];[inversion R|].
   rewrite (@take_one _ _ n separator (assemble xs) comment ltac:(discriminate) (silent _ _ _)).
   apply (compose A). apply (compose (@data_only separator comment I)).
   apply IH. exact (@remaining separator _ n ltac:(discriminate) R).
 - destruct fuel as [|n];[destruct (piece e);[contradiction|inversion H]|].
   rewrite (@take_one _ _ n _ _ _ N E). apply (compose A),IH;exact (@remaining _ _ _ N H).
Qed.
Lemma pop start finish style_ name content :
 (forall stack i,closeStyle name (pending style_ i::stack)=true) ->
 preserves content ->
 preserves (tokenAt start (StartStyle style_)::content++[tokenAt finish (StopStyle name)]).
Proof.
 intros C P u [i s f e o] tail.
 set (opened:=state (i+breaks start) (pending style_ i::s) f (connect i (i+breaks start) e) o).
 destruct (P u opened (tokenAt finish (StopStyle name)::tail)) as [[j h g z out] [M [H F]]].
 cbn [opened held faults] in H,F. subst h g.
 set (last:=state j (pending style_ i::s) f z out).
 exists (step u (tokenAt finish (StopStyle name)) tail last).
 split.
 - cbn [app scanTokens]. rewrite <-app_assoc. cbn [app]. exact M.
 - unfold last. cbn [step slice instruction]. rewrite C. now split.
Qed.
Lemma label_preserves s refs : preserves (expandLabel refs (labelTokens s)).
Proof.
 induction s;[apply empty_preserves|].
 apply (compose (@data_only (AuthoringProgram.labelUnit a) (TextRun [a]) I)). exact IHs.
Qed.
Lemma expand_concat refs a b :
 expandLabel refs (a++b)=expandLabel refs a++expandLabel refs b.
Proof.
 induction a as [|[s x] a IH];[reflexivity|]. destruct x;cbn [expandLabel app instruction];
 rewrite IH;try reflexivity;now rewrite <-app_assoc.
Qed.
Theorem expanded refs f : preserves (expandLabel refs (expectedTokens f)).
Proof.
 induction f as [css s|url title css s|l|css f IH|a A b B|];cbn [expectedTokens styling expandLabel instruction].
 - rewrite expand_concat. apply pop;[reflexivity|apply label_preserves].
 - rewrite expand_concat. apply pop;[reflexivity|apply label_preserves].
 - apply pop;[reflexivity|]. unfold tokens. apply label_steps,le_n.
 - rewrite expand_concat. apply pop;[reflexivity|exact IH].
 - rewrite expand_concat. now apply compose.
 - apply empty_preserves.
Qed.
Theorem whole_document refs f :
 let final:=inspect refs (wire f) in held final=[] /\ faults final=[].
Proof.
 unfold inspect. rewrite whole_format. cbn zeta.
 destruct (expanded refs f (countIf (Nat.eqb 95) (wire f)) initial []) as [last [E [A B]]].
 rewrite append_nil in E. rewrite E. exact (conj A B).
Qed.
Print Assumptions whole_document.
