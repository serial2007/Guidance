(* Four delimiters share the same closer search. Prove the writer's
   actual decision, including cell/label checks, in an arbitrary suffix.
   The projection proof below handles attributes and continued rows. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations StringEditor Rank Balance ScopeBoundaries
 SourceLex SourceMarkup MathKernel MathProgram MathScope FormulaLocation
 FormulaWriterProgram PayloadProgram FormulaCodec DelimiterCuts DelimiterTrace
 ObjectStream RecoveryStream LocationLoop ContinuationProgram.
Require FormulaGuard HtmlKernel.

Lemma risk_at cell label l c tail :
 let next:=peek tail in
 FormulaGuard.conflict c next (HtmlKernel.alpha next) cell label=true ->
 collisions cell label (l++c::tail)=true.
Proof.
 induction l as [|a l IH];intro n;intro H.
 - change (orb (FormulaGuard.conflict c n (HtmlKernel.alpha n) cell label)
               (collisions cell label tail)=true). now rewrite H.
 - cbn [app collisions]. rewrite IH by assumption. now destruct (FormulaGuard.conflict a _ _ _ _).
Qed.
Theorem isolate cell label l c tail m separate :
 let n:=peek tail in let s:=l++c::tail in
 FormulaGuard.conflict c n (HtmlKernel.alpha n) cell label=true ->
 authored m separate cell label s=candidate true m (protectedTex s).
Proof.
 intros n s H. unfold authored,spell,choice,s. rewrite (risk_at cell label l c tail H).
 unfold needsProtection. now destruct (orb _ (starts _ _)).
Qed.

(* The first and only legal end must terminate the WHOLE emitted
   spelling. In particular it cannot be a dollar or slash inside data. *)
Theorem authored_pair refs prior m separate cell label s tail :
 let raw:=authored m separate cell label s in
 nextToken refs prior (raw++tail)=take (length raw) (Equation m s) /\
 exists d body,raw=candidate d m body /\ decodePayload (trim body)=s /\
  (forall k, First d m (body++endToken d m++tail) k <-> k=length body).
Proof.
 unfold authored. split;[apply full_round_trip|].
 pose proof (writer_domain m separate (collisions cell label s) s) as H.
 unfold spell. destruct (choice _ _ _ _) as [d p]. destruct H as [B [U R]].
 exists d,p. split;[reflexivity|]. split;[exact R|].
 pose proof (proj2 (@opener_ok d m p tail B U)) as E.
 apply (proj1 (exact_end d m p tail)) in E. apply first_close in E.
 intro k. split.
 - intro F. apply first_close in F. congruence.
 - intro F. subst k. now apply first_close.
Qed.

(* On entering a nonblank physical row the highlighter consumes exactly
   the first eligible close on the projected row, including both units.
   Both suffixes retain their original absolute coordinates. *)
Theorem continuation d line projection syntax :
 blank line=false -> length syntax=length line -> length projection=length line ->
 (resume d line projection syntax=Carry <-> forall k,~First d true syntax k) /\
 (forall k,First d true syntax k ->
    resume d line projection syntax=Resume (k+2) (skipn (k+2) line) (skipn (k+2) projection) /\
    k+2<=length line /\ k+2<=length projection /\
    forall other,First d true syntax other -> other=k).
Proof.
 intros B L R. unfold resume. rewrite B. split.
 - split.
   + intro H. apply no_partial_match. destruct (closeAt d true syntax);congruence.
   + intro H. apply no_partial_match in H. now rewrite H.
 - intros k E. apply first_close in E. rewrite E. split;[reflexivity|].
   pose proof (@before_stop d true syntax k E) as V.
   assert (W:mathWidth d true=2) by now destruct d. rewrite W,L in V.
   split;[exact V|]. split;[now rewrite R|].
   intros other H. apply first_close in H. congruence.
Qed.

(* Select the occurrence by its ordinal in a mixed stream, not by TeX
   equality or an old width supplied by a caller. *)
Definition formula m separate cell label tex :=
 Math m separate (collisions cell label tex) tex.
Lemma split_observed before middle after ts :
 map observe ts=map expected (before++middle::after) ->
 exists l t r,ts=l++t::r /\ flat_map slice l=wire before /\
   slice t=emit middle /\ flat_map slice r=wire after.
Proof.
 revert ts. induction before as [|x xs IH];intros [|a ts] E;try discriminate.
 - injection E as D _ T. exists [],a,ts. repeat split;try assumption.
   clear D. revert ts T. induction after as [|b bs J];intros [|t ts] E;try discriminate;[reflexivity|].
   injection E as A _ B. cbn [flat_map]. rewrite A,(J ts B). reflexivity.
 - injection E as A _ B. destruct (IH ts B) as [l [t [r [-> [L K]]]]].
   exists (a::l),t,r. split;[reflexivity|]. split;[cbn [flat_map];now rewrite A,L|exact K].
Qed.

Theorem delete_formula refs before after m separate cell label tex :
 let item:=formula m separate cell label tex in
 let old:=wire (before++item::after) in
 let pos:=length (wire before) in
 let loc:=DelimiterTrace.lookup pos (index (fun _=>true) 0 (tokens refs old)) in
 let body:=authored m separate cell label tex in
 let fresh:=splice old (LocationLoop.first loc) (DelimiterCuts.extent loc) [] in
 selected old (LocationLoop.first loc) (DelimiterCuts.extent loc)=body /\
 fresh=wire (before++after) /\
 map observe (tokens refs fresh)=map expected (before++after) /\
 splice fresh pos 0 body=old.
Proof.
 intros item old pos loc body fresh.
 destruct (split_observed before item after _ (full_stream refs _)) as [l [t [r [E [L [T R]]]]]].
 pose proof (@index_correct refs old (fun _=>true) l t r [] E eq_refl) as C.
 cbn zeta in C. rewrite L,T,R in C.
 change (complete loc old (wire before) body (wire after)) in C.
 destruct C as [A [_ [S V]]]. specialize (V []).
 destruct V as [F U]. split;[exact S|].
 assert (J:fresh=wire (before++after)) by (rewrite join;exact F).
 split;[exact J|]. split;[rewrite J;apply full_stream|].
 unfold pos. rewrite <-A. exact U.
Qed.

Print Assumptions isolate.
Print Assumptions authored_pair.
Print Assumptions continuation.
Print Assumptions delete_formula.
