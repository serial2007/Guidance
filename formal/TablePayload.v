(* A table owns its pipes and padding. Its payload owns the markup.
   Persistent fields use the private one-pass encoders. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Selection Restriction Damage ScopeBoundaries MathScope SourceLex SourceMarkup
 SourceLayers SourceBlocks ContainerProgram InlineProgram CodeSpanProgram.
Require InlineScope CodeSpan CodePayload CodeCell AttributeCodec LinkWireProgram
 StyledCodeRun StyledPayload EmphasisProgram AnchorStream CodeStream HtmlSequence
 FenceProgram TableWire CellFieldProgram CellEdges RetainedRows SpanRow
 FencedCommand ClipboardDelivery ImageTarget.
Definition noPipe x:=any (Nat.eqb 124) x=false.
Lemma attribute_free title metadata s:noPipe (LinkWireProgram.attribute title metadata s).
Proof.
 pose proof (AttributeCodec.encoded_safe title metadata s) as H.
 revert H. generalize (LinkWireProgram.attribute title metadata s).
 intro xs. induction xs as [|c t IH];[reflexivity|].
 intros [[_ [_ [_ [_ [_ [P _]]]]]] T].
 unfold noPipe in *. cbn [any]. destruct (Nat.eqb 124 c) eqn:F;[apply eqb_true in F;subst;discriminate|now apply IH].
Qed.
Definition protect more s:=orb more (any (Nat.eqb 124) s).
Lemma protected more s:noPipe (payload (protect more s) s).
Proof.
 unfold payload. destruct (protectCode _ _) eqn:E.
 - unfold noPipe. rewrite !CodePayload.any_cat,(attribute_free false false s). reflexivity.
 - unfold protectCode,protect in E. destruct (any (Nat.eqb 124) s) eqn:P;[|exact P].
   repeat apply AttributeCodec.no_or in E as [_ E]. discriminate.
Qed.
Lemma inside more s:noPipe (insideCode (payload (protect more s) s)).
Proof.
 unfold insideCode. destruct (padding _);[|apply protected].
 unfold noPipe. cbn [any]. now rewrite CodePayload.any_cat,(protected more s).
Qed.
Lemma both x tail:noPipe x ->Interior tail ->
 (exists c t,tail=c::t /\ Interior t) ->
 Interior (x++tail) /\ (exists c t,x++tail=c::t /\ Interior t).
Proof.
 induction x as [|c t IH];intros P A T;[auto|].
 unfold noPipe in P. cbn [any] in P. destruct (Nat.eqb 124 c) eqn:C;[discriminate|].
 destruct (IH P A T) as [B [d [u [E U]]]]. cbn [app]. split;[|now exists c,(t++tail)].
 destruct (Nat.eqb c 92) eqn:F.
 - apply eqb_true in F. subst c. rewrite E. now apply QuoteField.
 - apply UnitField;[intro H;subst;discriminate|intro H;subst;discriminate|exact B].
Qed.
Lemma span_inside more s:Interior (writeCode (protect more s) s).
Proof.
 unfold writeCode. set (x:=payload _ _).
 assert (F:Interior (fence x) /\ exists c t,fence x=c::t /\ Interior t).
 { unfold fence. destruct (any _ _).
   - split;[|exists 96,[96];split;[reflexivity|]];repeat (apply UnitField;try discriminate);constructor.
   - split;[|exists 96,[];split;[reflexivity|]];repeat (apply UnitField;try discriminate);constructor. }
 apply TableWire.inside_join;[apply F|]. exact (proj1 (both _ _ (inside more s) (proj1 F) (proj2 F))).
Qed.
Lemma wrap_inside m x:Interior x ->Interior (EmphasisProgram.wrap m x).
Proof.
 assert (S:Interior (EmphasisProgram.stars m)) by (destruct m as [[] [] []];cbv;repeat (apply UnitField;try discriminate);constructor).
 assert (D:Interior (EmphasisProgram.deletion m)) by (destruct m as [[] [] []];cbv;repeat (apply UnitField;try discriminate);constructor).
 intro X. unfold EmphasisProgram.wrap. repeat apply TableWire.inside_join;assumption.
Qed.
Definition span m more s:=EmphasisProgram.wrap m (writeCode (protect more s) s).
Lemma enclosedSpan m more s:exists first mid,
 span m more s=first::mid++[first] /\ (first=96 \/ first=42 \/ first=126).
Proof. apply SpanRow.wrapped_edges. Qed.

Fixpoint marks (s:Text):Prop:=match s with
 | []=>True|c::t=>(c=42 \/ c=126) /\ marks t end.
Lemma singleton s:marks s ->forall fuel a,length s<=fuel ->
 splitCell fuel s a=[a++s].
Proof.
 induction s as [|c t IH];intros H fuel a L.
 - destruct fuel;now rewrite append_nil.
 - destruct H as [C M]. destruct fuel as [|n];[inversion L|].
   apply le_S_n in L.
   assert (K:splitCell (S n) (c::t) a=splitCell n t (a++[c])) by (destruct C as [-> | ->];reflexivity).
   rewrite K,IH,<-app_assoc by assumption. reflexivity.
Qed.
Lemma mark_prefix start:marks start ->forall rest fuel a,
 splitCell (length start+fuel) (start++rest) a=splitCell fuel rest (a++start).
Proof.
 induction start as [|c t IH];intros H rest n a;[now rewrite append_nil|].
 destruct H as [C M].
 assert (K:splitCell (S (length t+n)) (c::t++rest) a=
   splitCell (length t+n) (t++rest) (a++[c])) by (destruct C as [-> | ->];reflexivity).
 cbn [length Nat.add app]. rewrite K,IH,<-app_assoc by assumption. reflexivity.
Qed.
Lemma marked_code start stop more s:marks start ->marks stop ->
 let x:=writeCode more s in
 cellRows (start++x++stop)=[start++x++stop].
Proof.
 intros A B x. destruct (SpanRow.two_tick s more) as [t [T _]]. fold x in T.
 assert (O:cellOpaque (start++x++stop)=false).
 { rewrite T. destruct start as [|c ns];[reflexivity|].
   destruct A as [[-> | ->] _];reflexivity. }
 assert (W:codeWidth (x++stop)=Some (length x)).
 { apply CodeSpan.exact_code_width. destruct stop as [|c ns];[reflexivity|].
   destruct B as [[-> | ->] _];reflexivity. }
 unfold cellRows. rewrite O,length_app,mark_prefix by exact A. cbn [app].
 rewrite length_app. assert (V:protectedWidth (x++stop)=length x).
 { rewrite T in W|-*. change (match codeWidth ((96::t)++stop) with
    | Some n=>n | None=>equalRun 96 ((96::t)++stop) end=length (96::t)). now rewrite W. }
 assert (U:splitCell (length x+length stop) (x++stop) start=
   splitCell ((length x+length stop)-1) (skipn (protectedWidth (x++stop)) (x++stop))
    (start++firstn (protectedWidth (x++stop)) (x++stop))).
 { rewrite T. replace (length (96::t)+length stop-1) with (length t+length stop)
    by (cbn [length Nat.add Nat.sub];now destruct (length t+length stop)).
   reflexivity. }
 rewrite U,V,drop_prefix,keep_prefix. rewrite singleton,<-app_assoc by
   (try assumption;rewrite T;cbn [length Nat.add Nat.sub];destruct (length t+length stop) eqn:G;
     pose proof (plus_left (length stop) (length t)) as P;rewrite comm,G in P;exact P).
 reflexivity.
Qed.
Theorem span_rows m more s:cellRows (span m more s)=[span m more s].
Proof.
 unfold span,EmphasisProgram.wrap. rewrite !(app_assoc (EmphasisProgram.deletion m) (EmphasisProgram.stars m)).
 apply marked_code;destruct m as [[] [] []];cbv;intuition.
Qed.

Require StyledCodeField CodeField.
Definition clean s:=noPipe s /\ RetainedRows.plain s=true.
Lemma join x y:clean x -> clean y -> clean (x++y).
Proof.
 intros [P X] [Q Y]. split;[unfold noPipe in *;now rewrite CodePayload.any_cat,P,Q|now apply SpanRow.combine].
Qed.
Lemma quoted s:clean (FenceProgram.token s).
Proof.
 assert (A:forall c,clean (FenceProgram.quoteUnit c)).
 { intro c. do 127 (destruct c;[split;reflexivity|]). split;reflexivity. }
 induction s;[split;reflexivity|]. apply join;auto.
Qed.
Lemma literal s:clean (InlineScope.codePayload s).
Proof.
 assert (A:forall c,clean (encodeCodeUnit c)).
 { intro c. do 125 (destruct c;[split;reflexivity|]). split;reflexivity. }
 induction s;[split;reflexivity|]. apply join;auto.
Qed.
Lemma css_clean s:clean (LinkWireProgram.attribute true false s).
Proof.
 split;[apply attribute_free|].
 pose proof (AttributeCodec.encoded_safe true false s) as K. revert K.
 generalize (LinkWireProgram.attribute true false s). intro t. induction t as [|c t IH];[reflexivity|].
 intros [[_ [_ [_ [P _]]]] H]. cbn [RetainedRows.plain]. unfold LF. now rewrite P,IH.
Qed.
Definition name lang css:=match css with
 | []=>FenceProgram.token lang | _=>StyledCodeField.styledName lang css end.
Definition inner lang css s:=name lang css++34::62::InlineScope.codePayload s.
Lemma middle lang css s:clean (inner lang css s).
Proof.
 apply join.
 - destruct css;[apply quoted|]. apply join;[apply quoted|]. apply join;[split;reflexivity|apply css_clean].
 - change (clean ((34::[62])++InlineScope.codePayload s)). apply join;[split;reflexivity|apply literal].
Qed.
Definition program:=StyledCodeField.styledField.
Lemma as_field l c s:
 program l c s=codeOpening++inner l c s++codeClosing.
Proof. destruct c;unfold program,StyledCodeField.styledField,CodeCell.writeField,InlineScope.serialized,inner,name;now rewrite <-!app_assoc. Qed.
Lemma block_inside l c s:Interior (program l c s) /\ RetainedRows.plain (program l c s)=true.
Proof.
 destruct (middle l c s) as [B W]. rewrite as_field.
 assert (K:Interior codeClosing) by (repeat (apply UnitField;try discriminate);constructor).
 split.
 - apply TableWire.inside_join;[repeat (apply UnitField;try discriminate);constructor|].
   refine (proj1 (both _ _ B K _)). eexists _,_;split;[reflexivity|].
   repeat (apply UnitField;try discriminate);constructor.
 - apply SpanRow.combine;[reflexivity|]. apply SpanRow.combine;[exact W|reflexivity].
Qed.
Lemma finish a t z:
 (a=96 \/ a=42 \/ a=126 \/ a=60) -> (z=96 \/ z=42 \/ z=126 \/ z=62) ->
 CellFieldProgram.finish false (a::t++[z])=a::t++[z].
Proof.
 intros A Z. unfold CellFieldProgram.finish,CellFieldProgram.distinguish.
 rewrite CellEdges.non_task by (destruct A as [->|[->|[-> | ->]]];reflexivity).
 cbn [negb andb]. rewrite CellEdges.interior.
 destruct A as [->|[->|[-> | ->]]],Z as [->|[->|[-> | ->]]];reflexivity.
Qed.
Lemma span_finish m more text:CellFieldProgram.finish false (span m more text)=span m more text.
Proof. destruct (enclosedSpan m more text) as [a [t [-> D]]]. apply finish;tauto. Qed.
Lemma program_finish lang css s:CellFieldProgram.finish false (program lang css s)=program lang css s.
Proof.
 rewrite as_field.
 change codeClosing with ((60::47::99::111::100::101::62::60::47::112::114::[101])++[62]).
 rewrite !app_assoc.
 match goal with |- _= ?t++[62]=>exact (finish 60 (skipn 1 t) 62 (or_intror (or_intror (or_intror eq_refl))) (or_intror (or_intror (or_intror eq_refl)))) end.
Qed.

(* A single dispatch consumes the recovered, trimmed field. A code
   wrapper masks paragraph markers. Ordinary content uses the same
   inline reader as prose. Unsupported multi-paragraph fields are
   represented by their full sequence, never just the first paragraph. *)
Open Scope md_scope.
Inductive Value:=
 | Narrative (ink:list StyledPayload.Ink)
 | Listing (language css data:Text).
Definition readUnit refs s:=
 match codeCell s with
 | Some (tag,data)=>
   let attrs:=match cellFace tag with HtmlFace _ _ fields _=>fields | _=>[] end in
   Listing (getName "lang" attrs) (getName "style" attrs) (entities data)
 | None=>Narrative (StyledPayload.output (ink (inspect refs s)))
 end.
Definition read refs s:=map (readUnit refs) (cellRows s).
Definition inlineValue m text:=
 Narrative [(StyledCodeRun.desired m,AnchorStream.EmbeddedValue (CodeStream.CodeValue text))].
Lemma span_value refs m more text:
 read refs (span m more text)=[inlineValue m text].
Proof.
 unfold read. rewrite span_rows. cbn [map].
 assert (K:codeCell (span m more text)=None).
 { destruct (enclosedSpan m more text) as [a [t [-> [->|[-> | ->]]]]];reflexivity. }
 unfold readUnit. rewrite K. unfold span.
 rewrite (proj2 (proj2 (StyledCodeRun.exact_run _ _ _ _))). reflexivity.
Qed.
Lemma name_ok lang css s:
 codeCell (program lang css s)=Some (name lang css,InlineScope.codePayload s).
Proof.
 destruct css.
 - exact (proj1 (InlineScope.every_native_code_field lang s false false)).
 - apply StyledCodeField.marked_read.
Qed.
Lemma face_ok lang css:
 let attrs:=(rawASCII "lang",lang)::[(rawASCII "style",css)] in
 cellFace (name lang css)=HtmlFace "code" "code" attrs (authorStyles attrs).
Proof. destruct css;[apply CodeField.language_face|apply StyledCodeField.marked_face]. Qed.
Theorem program_value refs lang css s:
 read refs (program lang css s)=[Listing lang css s].
Proof.
 unfold read,cellRows,cellOpaque. rewrite name_ok. cbn [map].
 unfold readUnit. rewrite name_ok,face_ok. unfold InlineScope.codePayload.
 rewrite (CodeCell.every_atom _ CodeCell.cell_unit). reflexivity.
Qed.
Definition ordinary s:Prop:=
 Interior s /\ RetainedRows.plain s=true /\
 CellFieldProgram.finish false s=s /\ cellRows s=[s] /\ codeCell s=None.
Inductive Field:=
 | Blank
 | Span (m:EmphasisProgram.Marks) (more:bool) (text:Text)
 | Program (lang css text:Text)
 | Styled (f:HtmlSequence.Fragment) (safe:ordinary (HtmlSequence.wire f))
 | Mixed (es:list AnchorStream.Element) (safe:ordinary (AnchorStream.assemble es)).
Definition body f:=match f with
 | Blank=>[]
 | Span m p x=>span m p x
 | Program lang css x=>program lang css x
 | Styled x _=>HtmlSequence.wire x
 | Mixed es _=>AnchorStream.assemble es end.
Definition requested f:=match f with
 | Blank=>Narrative []
 | Span m _ x=>inlineValue m x
 | Program lang css x=>Listing lang css x
 | Styled x _=>Narrative (StyledPayload.requested x [])
 | Mixed es _=>Narrative (StyledPayload.tagged [] (map AnchorStream.expected es)) end.
Definition encode f:=CellFieldProgram.finish false (body f).
Lemma finished f:encode f=body f.
Proof.
 destruct f;[reflexivity|apply span_finish|apply program_finish|apply safe|apply safe].
Qed.
Lemma single f:Interior (encode f) /\ RetainedRows.plain (encode f)=true.
Proof.
 rewrite finished. destruct f.
 - split;[constructor|reflexivity].
 - split;[apply wrap_inside,span_inside|apply SpanRow.marks_plain,SpanRow.inline_plain].
 - apply block_inside.
 - split;apply safe.
 - split;apply safe.
Qed.
Theorem round_trip refs f:
 read refs (encode f)=[requested f].
Proof.
 rewrite finished. destruct f as [|m p x|l css text|fragment H|es H].
 - reflexivity.
 - apply span_value.
 - apply program_value.
 - cbn [body requested]. destruct H as [_ [_ [_ [A B]]]]. unfold read,readUnit. rewrite A.
   cbn [map]. rewrite B,(proj2 (proj2 (StyledPayload.exact_styles refs fragment))). reflexivity.
 - cbn [body requested]. destruct H as [_ [_ [_ [A B]]]]. unfold read,readUnit. rewrite A.
   cbn [map]. rewrite B,(proj2 (proj2 (StyledPayload.mixed_row refs es))). reflexivity.
Qed.
Print Assumptions round_trip.
