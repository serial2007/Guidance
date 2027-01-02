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

Definition passive x:=match x with
 | TextRun _ | Equation _ _ | Picture _ _ _ | CodeRun _ | OpaqueHtml _ _=>True
 | _=>False end.

Lemma single raw x e :
 readValue (tokenAt raw x)=[expected e] -> passive x.
Proof.
 destruct e as [c|[obj|k s]];destruct x;intro;try exact I;discriminate.
Qed.

Lemma expand_concat refs a b :
 expandLabel refs (a++b)=expandLabel refs a++expandLabel refs b.
Proof.
 induction a as [|[s x] a IH];[reflexivity|]. destruct x;cbn [expandLabel app instruction];
 rewrite IH;try reflexivity;now rewrite <-app_assoc.
Qed.
