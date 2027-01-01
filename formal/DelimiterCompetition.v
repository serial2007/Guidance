(* MD4C is an external producer. Quantify over its callbacks, including
   synthetic pointers and reordered slices. Bounds are byte bounds. A
   non-text event has no authority to expose syntax. *)
From Corelib Require Import Lists.ListDef.
Require Import CallbackProgram.
Require CallbackRows ReferenceSearch ReferenceSelection ReferenceRanges.
Require Import EditRender Operations StringEditor Rank Balance Damage
 InlineProgram InlineScope MathKernel MathProgram MathScope SourceLex SourceMarkup
 SourceBlocks MarkdownGrammar SourcePriority DelimiterCuts DelimiterTrace
 ReferenceProgram References ReferenceChain LocationProgram.

Definition exposes total pos e :=
 let '(a,z):=InlineProgram.exposed (rowBegin e) (CallbackProgram.offset e) (CallbackProgram.count e) (slashBefore e) in
 andb (InlineProgram.accepted (CallbackProgram.offset e) (CallbackProgram.count e) total (rowBegin e) (rowEnd e))
      (andb (claimed (codeText e) (CallbackProgram.nested e)) (inRow a z pos)).
Fixpoint visible total pos es :=
 match es with []=>false | e::rest=>orb (exposes total pos e) (visible total pos rest) end.

Theorem byte_witness total pos es :
 visible total pos es=true ->
 exists e, DelimiterCuts.In e es /\ exposes total pos e=true /\ pos<total /\ rowBegin e<=pos /\
   (codeText e=false \/ CallbackProgram.nested e=false) /\
   (CallbackProgram.offset e<=pos \/ (slashBefore e=true /\ S pos=CallbackProgram.offset e)).
Proof.
 induction es as [|e es IH];[discriminate|].
 cbn [visible]. destruct (exposes total pos e) eqn:H.
 - intros _. exists e. split;[now left|]. split;[exact H|].
   unfold exposes in H. apply andb_iff in H. destruct H as [A H].
   pose proof (@exposure_inside _ _ _ _ _ (slashBefore e) A) as B. unfold InlineProgram.exposed in B.
   apply andb_iff in H. destruct H as [C P]. unfold inRow in P.
   apply andb_iff in P. destruct P as [L R]. apply le_bool in L,R.
   destruct B as [F [U [V Z]]]. split;[exact (trans R Z)|].
   split;[exact (trans F L)|]. split.
   + unfold claimed in C. destruct (codeText e),(CallbackProgram.nested e);auto;discriminate.
   + destruct (andb _ _) eqn:S0;[|left;destruct (CallbackProgram.offset e);exact L].
     apply andb_iff in S0. destruct S0 as [D T].
     destruct (CallbackProgram.offset e) as [|k];[left;apply le_0_n|].
     assert (K:k<=pos) by (destruct k;exact L).
     inversion K;[right;auto|left;now apply le_n_S].
 - intro V. destruct (IH V) as [x [I T]]. exists x. split;[now right|exact T].
Qed.

(* Opaque callbacks must leave no opening or closing TeX token behind.
   Even a closer in a different, visible callback cannot change this. *)
Definition projected total es byte html c :=
 syntaxUnit (negb (visible total byte es)) html c.
Theorem opaque_position total es byte html c next :
 visible total byte es=false ->
 openMath (projected total es byte html c) next=false /\
 forall dollar display, closesMath dollar display (projected total es byte html c) next=false.
Proof.
 intro V. unfold projected. rewrite V.
 pose proof (@markup_never_supplies_tokens c true html eq_refl) as H.
 unfold mathToken in H. unfold openMath,closesMath. cbn [negb].
 destruct (Nat.eqb (syntaxUnit true html c) 36),
          (Nat.eqb (syntaxUnit true html c) 92);try discriminate.
 split;[reflexivity|]. now intros [] [].
Qed.

(* The second scanner consumes a single ordinary unit or one escape.
   In particular a bare ]( does not prove that a label exists, and a
   literal tick cannot acquire an arbitrary raw suffix. *)
Theorem no_secondary_owner refs prior rest :
 lexicalStart 93 (40::rest)=DestinationStart /\
 nextToken refs prior (93::40::rest)=take 1 (TextRun [93]) /\
 plainStep 93 40 true=1 /\ plainStep 96 (peek rest) (negb (isEmpty rest))=1.
Proof. repeat split. Qed.

Fixpoint walkEscapes (n:nat) (s:Text) : Text :=
 match n,s with
 | S k,x::y::r=>if Nat.eqb (plainStep x y true) 2 then walkEscapes k r else s
 | _,_=>s end.
Theorem slash_parity n rest :
 walkEscapes n (slashPairs n++36::rest)=36::rest /\
 walkEscapes (S n) (slashPairs n++92::36::rest)=rest /\
 plainStep 92 LF true=1 /\ plainStep 92 13 true=1.
Proof. induction n;[repeat split|exact IHn]. Qed.
Theorem uncovered_math c next :
 openMath c next=true -> leading c next (openMath c next)=MathStart.
Proof. apply math_before_escape. Qed.

(* The receiver remembers a break separately from the soft-break flag.
   Invisible declaration rows keep their raw spelling. A break emitted
   inside a connected opaque span still belongs to that span. *)
Theorem break_ownership destination reference code prior spelling prepared :
 targetContinuation true destination reference=false /\
 prepareRow (protectField false false true (targetContinuation true destination reference))
            spelling prepared=spelling /\
 joinedBreak code true (syntaxBreak prior true true)=prior.
Proof. destruct prior,code;repeat split. Qed.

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

Lemma event_needed obs i c next :
 openMath (syntax (view obs i c)) next=true ->
 exists e, DelimiterCuts.In e (reports obs) /\
 exposes (extentBytes obs) (byteAt obs i) e=true /\ byteAt obs i<extentBytes obs /\
 rowBegin e<=byteAt obs i /\ (codeText e=false \/ CallbackProgram.nested e=false) /\
 (CallbackProgram.offset e<=byteAt obs i \/ (slashBefore e=true /\ S (byteAt obs i)=CallbackProgram.offset e)).
Proof.
 intro H. apply byte_witness.
 destruct (visible _ _ _) eqn:V;[reflexivity|].
 pose proof (proj1 (opaque_position _ _ _ (htmlAt obs i) c next V)) as N.
 change (openMath (syntax (view obs i c)) next=false) in N. congruence.
Qed.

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
Theorem projected_index obs raw refs pre t post :
 let xs:=tagSource obs 0 raw in
 let wire:=shielded xs in
 let ts:=tokens refs wire in
 ts=pre++t::post ->
 let pos:=length (flat_map slice pre) in
 let loc:=DelimiterTrace.lookup pos (DelimiterTrace.index (fun _=>true) 0 ts) in
 exists left body right,
   raw=left++body++right /\ length left=pos /\ length body=length (slice t) /\
   complete loc raw left body right.
Proof.
 intros xs wire ts T pos loc.
 pose proof (@DelimiterTrace.index_correct refs wire (fun _=>true) pre t post [] T eq_refl) as C.
 change (complete loc wire (flat_map slice pre) (slice t) (flat_map slice post)) in C.
 pose proof (owns_every_unit refs wire) as A. change (flat_map slice ts=wire) in A.
 rewrite T,join_slices in A. cbn [flat_map] in A.
 destruct (divide xs _ _ (eq_sym A)) as [l [more [E [L M]]]].
 destruct (divide more _ _ M) as [b [r [B [D R]]]].
 assert (F:raw=originalUnits l++originalUnits b++originalUnits r).
 { rewrite <-(original_exact obs 0 raw). change (originalUnits xs=originalUnits l++originalUnits b++originalUnits r).
   rewrite E,B. unfold originalUnits. now rewrite !InlineScope.map_concat. }
 assert (P:length (originalUnits l)=pos) by (unfold pos;rewrite <-L; symmetry;apply mask_positions).
 assert (N:length (originalUnits b)=length (slice t)) by (rewrite <-D; symmetry;apply mask_positions).
 exists (originalUnits l),(originalUnits b),(originalUnits r). split;[exact F|].
 split;[exact P|]. split;[exact N|].
 destruct C as [I [J _]]. rewrite length_app in J.
 change (LocationLoop.first loc=pos) in I.
 assert (W:extent loc=length (originalUnits b)).
 { unfold extent. rewrite I,J,N. unfold pos. apply sub_plus. }
 unfold complete. split;[congruence|]. split;[rewrite length_app,P,N;exact J|].
 rewrite W,I,<-P,F. split;[apply copy_exact|]. intro payload.
 split;[apply write_exact|apply write_inverse].
Qed.

Lemma at_projected obs raw i p c tail :
 shielded (tagSource obs i raw)=p++c::tail ->
 exists x, c=syntax (view obs (i+length p) x).
Proof.
 revert raw i. induction p as [|v p IH];intros [|x r] i H;try discriminate.
 - injection H as A B. exists x. now rewrite <-plus_n_O.
 - injection H as A B. cbn [length]. rewrite <-plus_n_Sm. exact (IH r (S i) B).
Qed.

Definition environment runs raw :=
 dictionary (codeGaps (sourceBlocks (asString (contextual runs raw)))).
Theorem reference_source runs raw :
 contextual runs raw =
 if containsOpen raw then flat_map emitRun (catalog runs)++raw else raw.
Proof.
 unfold contextual. rewrite (proj1 (context_exact (fun _=>[]) runs)). reflexivity.
Qed.

Lemma declaration_events runs r :
 DelimiterCuts.In r (catalog runs) ->
 hasMarker r=true /\ validSize r=true /\ parsed r=true /\
 exists n, ReferenceProgram.events r=docs n.
Proof.
 induction runs as [|x xs IH];[contradiction|].
 cbn [catalog]. destruct (ReferenceProgram.accepted x) eqn:E;[|exact IH].
 intros [R|R];[subst x|now apply IH]. unfold ReferenceProgram.accepted in E.
 apply andb_iff in E. destruct E as [A E].
 apply andb_iff in E. destruct E as [B E].
 apply andb_iff in E. destruct E as [C E].
 repeat split;try assumption. now apply no_content.
Qed.

(* InlineRows::shield with capture enabled. Both observations are made
   on the replacement result. The declaration reader only accepts a
   document-only callback sequence. The projection gives coordinates,
   never the text to save. *)
Theorem fresh_seam (read:CallbackProgram.Reader)
 left old value right :
 let raw:=splice (left++old++right) (length left) (length old) value in
 let obs:=captureInput (collect read) raw in let runs:=ReferenceSearch.declarations read raw in
 let wire:=shielded (tagSource obs 0 raw) in
 let refs:=environment runs raw in let ts:=tokens refs wire in
 raw=left++value++right /\
 wire=HtmlProgram.applyMask (nativeShield (collect read) raw) /\
 (forall other,ReferenceSelection.Collect read (ReferenceSearch.prepare read raw) other -> runs=other) /\
 contextual runs raw=(if containsOpen raw then flat_map emitRun (catalog runs)++raw else raw) /\
 (forall r,DelimiterCuts.In r (catalog runs) ->
   hasMarker r=true /\ validSize r=true /\ parsed r=true /\
   exists n,ReferenceProgram.events r=docs n) /\
 (forall r,DelimiterCuts.In r runs ->
   exists a z,raw=a++ReferenceProgram.spelling r++z /\
              selected raw (length a) (length (ReferenceProgram.spelling r))=ReferenceProgram.spelling r) /\
 (forall other,Lexes refs None wire other -> other=ts) /\
 forall pre t post,ts=pre++t::post ->
 let pos:=length (flat_map slice pre) in
 let loc:=DelimiterTrace.lookup pos (DelimiterTrace.index (fun _=>true) 0 ts) in
 (exists c tail state,wire=flat_map slice pre++c::tail /\
    earliest c (peek tail) (lexicalStart c tail) /\
    t=tokenAt (firstn (tokenWidth (c::tail) (nextToken refs state (c::tail))) (c::tail))
              (op (nextToken refs state (c::tail))) /\
    (openMath c (peek tail)=true ->
     exists e, DelimiterCuts.In e (reports obs) /\
       exposes (extentBytes obs) (byteAt obs pos) e=true)) /\
 (exists a b z,raw=a++b++z /\ length a=pos /\ length b=length (slice t) /\
    complete loc raw a b z).
Proof.
 intros raw obs runs wire refs ts. split;[apply write_exact|]. split;[apply native_projection|].
 split;[exact (proj1 (proj2 (ReferenceSelection.declarations_from_source read raw)))|].
 split;[apply reference_source|]. split;[apply declaration_events|].
 split;[exact (@ReferenceRanges.delivered_range read raw)|].
 assert (L:Lexes refs None wire ts) by apply lexical_cover.
 split;[intros other H;exact (lexical_unique _ _ _ _ H _ L)|].
 intros pre t post E pos loc. split.
 - rewrite E in L.
   destruct (trace_dispatch refs pre _ _ _ _ L) as [c [tail [state [A [B C]]]]].
   exists c,tail,state. split;[exact A|]. split;[apply actual_priority|]. split;[exact C|].
   destruct (at_projected obs raw 0 _ _ _ A) as [x X].
   rewrite X. intro M. destruct (event_needed obs pos x (peek tail) M) as [e [I [J _]]].
   exists e. exact (conj I J).
 - exact (projected_index obs raw refs pre t post E).
Qed.
Print Assumptions fresh_seam.
Print Assumptions slash_parity.
Print Assumptions break_ownership.

(* Every original syntax byte, not merely a total count. The following
   equivalence rules out a visible byte borrowed from a different column
   after an arbitrary mixture of BMP and supplementary characters. *)
Lemma literal_unchanged a b c next :
 openMath (syntaxUnit a b c) next=true -> syntaxUnit a b c=c /\ c<128.
Proof.
 unfold syntaxUnit. destruct (andb a _);[discriminate|].
 destruct (andb b _);[discriminate|].
 unfold openMath. intro E. split;[reflexivity|].
 destruct (Nat.eqb c 36) eqn:D.
 - apply eqb_true in D. subst. apply le_bool;reflexivity.
 - destruct (Nat.eqb c 92) eqn:S;[|discriminate].
   apply eqb_true in S. subst. apply le_bool;reflexivity.
Qed.
Theorem actual_opener (read:CallbackProgram.Reader) (prefix:StringEditor.string) c tail next :
 let left:=units prefix in let raw:=left++c::tail in
 let obs:=captureInput (collect read) raw in
 let p:=length left in let q:=length (ParserBytesProgram.encode left) in
 openMath (syntax (view obs p c)) next=true ->
 openMath c next=true /\ byteAt obs p=q /\ skipn q (inputBytes obs)=c::ParserBytesProgram.encode tail /\
 exists e depth code at_ n,
  DelimiterCuts.In (CallbackProgram.Characters code at_ n) (delivered (CallbackProgram.parse read (inputBytes obs))) /\
  receive (inputBytes obs) depth code at_ n=Some e /\
  exposes (length (inputBytes obs)) q e=true.
Proof.
 intros left raw obs p q M.
 pose proof (event_needed obs p c next M) as [e [I [X _]]].
 unfold view,syntax in M. cbn [unit literalRegion markupRegion] in M.
 destruct (literal_unchanged _ _ _ _ M) as [E L].
 destruct (@ParserPositions.exact_position left c tail (ParserBytes.words_fit prefix) L) as [_ [B A]].
 change (byteAt obs p=q) in B. change (skipn (byteAt obs p) (inputBytes obs)=c::ParserBytesProgram.encode tail) in A.
 rewrite E in M. rewrite B in A,X. split;[exact M|]. split;[exact B|].
 split;[exact A|].
 destruct (CallbackRows.no_fabricated_event read (inputBytes obs) e I) as [d [code [a [n [C D]]]]].
 exists e,d,code,a,n. exact (conj C (conj D X)).
Qed.
Print Assumptions actual_opener.
