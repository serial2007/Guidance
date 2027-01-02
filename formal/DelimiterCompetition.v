(* MD4C is an external producer. Quantify over its callbacks, including
   synthetic pointers and reordered slices. Bounds are byte bounds. A
   non-text event has no authority to expose syntax. *)
From Corelib Require Import Lists.ListDef.
Require Import CallbackProgram.
Require ReferenceSearch ReferenceSelection ReferenceRanges.
Require Import EditRender Operations StringEditor Rank Balance Damage InlineProgram InlineScope MathKernel MathProgram MathScope SourceLex SourceMarkup SourceBlocks MarkdownGrammar SourcePriority DelimiterCuts DelimiterTrace ReferenceProgram References LocationProgram.

Definition exposes total pos e :=
 let '(a,z):=InlineProgram.exposed (rowBegin e) (CallbackProgram.offset e) (CallbackProgram.count e) (slashBefore e) in
 andb (InlineProgram.accepted (CallbackProgram.offset e) (CallbackProgram.count e) total (rowBegin e) (rowEnd e))
      (andb (claimed (codeText e) (CallbackProgram.nested e)) (inRow a z pos)).
Fixpoint visible total pos es :=
 match es with []=>false | e::rest=>orb (exposes total pos e) (visible total pos rest) end.

(* Opaque callbacks must leave no opening or closing TeX token behind.
   Even a closer in a different, visible callback cannot change this. *)
Definition projected total es byte html c :=
 syntaxUnit (negb (visible total byte es)) html c.

(* The second scanner consumes a single ordinary unit or one escape.
   In particular a bare ]( does not prove that a label exists, and a
   literal tick cannot acquire an arbitrary raw suffix. *)

Fixpoint walkEscapes (n:nat) (s:Text) : Text :=
 match n,s with
 | S k,x::y::r=>if Nat.eqb (plainStep x y true) 2 then walkEscapes k r else s
 | _,_=>s end.

(* The receiver remembers a break separately from the soft-break flag.
   Invisible declaration rows keep their raw spelling. A break emitted
   inside a connected opaque span still belongs to that span. *)

(* The same winning branch must be found after any replacement, even
   when the new token straddles the old edit boundaries. *)
Lemma trace_dispatch refs pre :
 forall prior s t post, Lexes refs prior s (pre++t::post) ->
 exists c tail state,
   s=flat_map slice pre++c::tail /\
   lexicalStart c tail=choose priority c (peek tail) /\
   t=tokenAt (firstn (tokenWidth (c::tail) (nextToken refs state (c::tail))) (c::tail))
             (op (nextToken refs state (c::tail))).
Proof.
 induction pre as [|x xs IH];intros prior s t post H;cbn [app] in H;
 inversion H;subst.
 - do 3 eexists. split;[reflexivity|]. split;[apply first_applicable|reflexivity].
 - match goal with B:Lexes _ _ _ _|-_=>destruct (IH _ _ _ _ B) as [d [ds [st [A R]]]] end.
   exists d,ds,st. split;[|exact R].
   cbn [flat_map]. rewrite <-app_assoc,<-A. symmetry. apply take_drop.
Qed.

(* Each column carries the byte position from the UTF-8 lead-byte walk.
   The HTML stage may only hide extra markers, never unhide a code byte.
   Keep the source in the pair so a cut always returns its original data. *)
Require ParserBytesProgram ParserBytes ParserPositions HtmlProgram HtmlOwnership FastProgram FastPaths.
Record Capture := capture {
 inputBytes:Text; reports:list Report; htmlBits:list bool
}.
Definition extentBytes obs:=length (inputBytes obs).
Definition byteAt obs:=ParserPositions.byteFor (inputBytes obs).
Definition htmlAt obs:=HtmlProgram.atOffset (htmlBits obs).
Definition view obs i c :=
 tagged c (negb (visible (extentBytes obs) (byteAt obs i) (reports obs))) (htmlAt obs i).
Fixpoint tagSource obs i (s:Text) :=
 match s with []=>[] | c::tail=>view obs i c::tagSource obs (S i) tail end.
(* Only the byte trace is external. Compute all HTML decisions from
   the first projection, on exactly the spelling consumed by C++. *)
Definition byteView (callbacks:Text->list Report) raw :=
 let bs:=ParserBytesProgram.encode raw in capture bs (callbacks bs) [].
Definition firstProjection callbacks raw :=
 shielded (tagSource (byteView callbacks raw) 0 raw).
Definition nativeShield callbacks raw :=
 if FastProgram.skipBytes raw then raw else firstProjection callbacks raw.
Definition captureInput callbacks raw :=
 let obs:=byteView callbacks raw in
 let input:=firstProjection callbacks raw in
 capture (inputBytes obs) (reports obs) (HtmlProgram.regions input).
Lemma skip_next {A:Type} i (xs:list A) : skipn (S i) xs=skipn 1 (skipn i xs).
Proof. revert xs. induction i;intros [|v vs];try reflexivity. exact (IHi vs). Qed.
Lemma tag_composition bs reports_ bits s : forall i,
 shielded (tagSource (capture bs reports_ bits) i s)=
 HtmlProgram.coat (shielded (tagSource (capture bs reports_ []) i s)) (skipn i bits).
Proof.
 revert bits. induction s as [|c t IH];intros bits i;[reflexivity|].
 change (syntax (view (capture bs reports_ bits) i c)::
         shielded (tagSource (capture bs reports_ bits) (S i) t)=
  HtmlProgram.coat (syntax (view (capture bs reports_ []) i c)::
         shielded (tagSource (capture bs reports_ []) (S i) t)) (skipn i bits)).
 rewrite IH,skip_next.
 unfold view,syntax,htmlAt,HtmlProgram.atOffset.
 cbn [literalRegion markupRegion unit htmlBits].
 assert (N:skipn i (@nil bool)=[]) by now destruct i.
 rewrite N. destruct (skipn i bits) as [|b rest].
 - assert (Z:forall s,HtmlProgram.coat s []=s) by now intros []. cbn [skipn]. rewrite !Z. reflexivity.
 - cbn [HtmlProgram.coat skipn]. f_equal.
   unfold syntaxUnit,HtmlProgram.masked.
   destruct (andb _ (hiddenMarker c));[now destruct b|reflexivity].
Qed.
Theorem actual_projection callbacks raw :
 shielded (tagSource (captureInput callbacks raw) 0 raw)=
 HtmlProgram.applyMask (firstProjection callbacks raw).
Proof.
 unfold captureInput. cbn zeta. rewrite tag_composition,HtmlOwnership.fast_equivalent.
 reflexivity.
Qed.
Lemma original_exact obs i s : originalUnits (tagSource obs i s)=s.
Proof. revert i. induction s;intro i;[reflexivity|]. cbn. now rewrite IHs. Qed.
Theorem bypass_sound callbacks raw :
 nativeShield callbacks raw=firstProjection callbacks raw.
Proof.
 unfold nativeShield. destruct (FastProgram.skipBytes raw) eqn:Q;[|reflexivity].
 set (obs:=byteView callbacks raw). unfold firstProjection.
 pose proof (original_exact obs 0 raw) as E.
 pose proof (FastPaths.projection_empty (tagSource obs 0 raw)) as F.
 rewrite E in F. symmetry. exact (F Q).
Qed.
Theorem native_projection callbacks raw :
 shielded (tagSource (captureInput callbacks raw) 0 raw)=
 HtmlProgram.applyMask (nativeShield callbacks raw).
Proof. rewrite bypass_sound. apply actual_projection. Qed.

Lemma divide xs (a b:Text) :
 shielded xs=a++b ->
 exists l r, xs=l++r /\ shielded l=a /\ shielded r=b.
Proof.
 revert xs. induction a as [|c a IH];intros xs E.
 - exists [],xs. auto.
 - destruct xs as [|u xs];[discriminate|].
   injection E as C H. destruct (IH _ H) as [l [r [-> [L R]]]].
   exists (u::l),r. split;[reflexivity|]. split;[|exact R].
   change (syntax u::shielded l=c::a). now rewrite C,L.
Qed.

(* Transfer the entire occurrence, including inverse splice, from the
   projected token stream to the corresponding unmodified UTF-16 slice.
   No raw token position, width or reference dictionary is supplied. *)

Definition environment runs raw :=
 dictionary (codeGaps (sourceBlocks (asString (contextual runs raw)))).

(* InlineRows::shield with capture enabled. Both observations are made
   on the replacement result. The declaration reader only accepts a
   document-only callback sequence. The projection gives coordinates,
   never the text to save. *)

(* Every original syntax byte, not merely a total count. The following
   equivalence rules out a visible byte borrowed from a different column
   after an arbitrary mixture of BMP and supplementary characters. *)
