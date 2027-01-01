(* The decoder receives a single wire without the list of expected
   owners, their lengths, fence widths or intermediate row classes.
   Ordinary paragraphs use the inline reader. Opening and closing rows
   delimit one block even if two consecutive languages are identical. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Damage ScopeBoundaries ContainerProgram ContainerScope ContainerRepairProgram ContainerRepair
 RawSource RowIntervals RetainedRows FenceProgram FenceLexer FenceWriter FencedCommand
 SourceLex SourceMarkup SourceLayers.
Require CodeSpanProgram CodeStream AnchorStream HtmlSequence StyledPayload
 EmphasisProgram StyledCodeRun ParagraphProgram RuleOwnerProgram BlockCodec.
Inductive Part :=
 | Styled (f:HtmlSequence.Fragment)
 | Inline (m:EmphasisProgram.Marks) (protected:bool) (text:Text)
 | Program (wave:bool) (text language:Text)
 | Mixed (es:list AnchorStream.Element).
Inductive Decoded :=
 | Paragraph (body:list StyledPayload.Ink)
 | Listing (body language:Text).
Definition fragment b:=
 match b with
 | Mixed es=>AnchorStream.assemble es
 | Styled f=>HtmlSequence.wire f
 | Inline m protect text=>EmphasisProgram.wrap m (CodeSpanProgram.writeCode protect text)
 | Program wave text lang=>FenceWriter.encode text lang wave
 end.
Definition logical b:=
 match b with
 | Mixed es=>Paragraph (StyledPayload.tagged [] (map AnchorStream.expected es))
 | Styled f=>Paragraph (StyledPayload.requested f [])
 | Inline m _ text=>Paragraph [(StyledCodeRun.desired m,AnchorStream.EmbeddedValue (CodeStream.CodeValue text))]
 | Program _ text lang=>Listing text lang end.
Definition blockKind b:=match b with
 | Program _ _ _=>RuleOwnerProgram.KCode | _=>RuleOwnerProgram.KBody end.
Definition join l r:=ParagraphProgram.between (blockKind l) (blockKind r) false 0 0 0.
Fixpoint encode xs:Text:=match xs with
 | []=>[] | b::t=>fragment b++match t with []=>[] | h::_=>join b h++encode t end end.

(* Conditions on the single physical row produced by an inline writer.
   Its syntax must not open a new list, quote or fence at top level. *)
Definition regular s := s<>[] /\ RetainedRows.plain s=true /\
 ContainerProgram.kind (ContainerProgram.scan beginScope s)=Prose /\
 ContainerProgram.next (ContainerProgram.scan beginScope s)=beginScope.
Definition closed b:=match b with Program _ _ _=>True | _=>regular (fragment b) end.
Fixpoint supported xs:Prop:=match xs with
 | []=>True | b::t=>closed b /\ supported t end.

Inductive State :=
 | Done (items:list Decoded)
 | Pending (payload:list Text) (later:list Decoded)
 | Malformed.
Definition reduce refs r rest :=
 match role r,rest with
 | Body,Done t=>match original r with
     | []=>Done t
     | _=>Done (Paragraph (StyledPayload.output (ink (inspect refs (original r))))::t) end
 | Closing,Done t=>Pending [] t
 | Code,Pending xs t=>Pending (original r::xs) t
 | Opening,Pending (x::xs) t=>match BlockCodec.header (original r) with
    | Some (_,lang)=>Done (Listing (flatten (rows x xs)) lang::t)
    | None=>Malformed end
 | _,_=>Malformed end.
Fixpoint decodeRows refs xs:=match xs with
 | []=>Done [] | r::t=>reduce refs r (decodeRows refs t) end.
Definition decode refs raw:=decodeRows refs (referenceRows beginScope (physical raw)).

Lemma physical_join s t:physical (s++LF::t)=physical s++physical t.
Proof.
 rewrite suffix_cut. change (physical (s++[])++physical t=physical s++physical t).
 now rewrite append_nil.
Qed.
Lemma physical_next h k t:
 physical (fragment h++join h k++t)=physical (fragment h)++[]::physical t.
Proof.
 assert (J:join h k=LF::[LF]) by (destruct h,k;reflexivity).
 rewrite J. cbn [app]. rewrite physical_join.
 now rewrite physical_cons.
Qed.
Lemma code_follow wave text lang tail :
 referenceRows beginScope (physical (FenceWriter.encode text lang wave)++tail)=
 intendedRows wave text lang++referenceRows beginScope tail.
Proof.
 rewrite split_wire. cbn [app]. rewrite <-app_assoc.
 rewrite <-(raw_roles horizontal),<-(raw_roles horizontal tail).
 unfold intendedRows,intendedOpening,intendedEdge.
 cbn [app]. rewrite <-app_assoc.
 refine (proj2 (@close_restores horizontal beginScope
   (delimiter wave (requestedWidth wave text)++FenceProgram.token lang)
   [] (mark wave (requestedWidth wave text) (padding (FenceProgram.token lang)))
   0 (physical text) (delimiter wave (requestedWidth wave text)) tail
   ltac:(rewrite opener;reflexivity) ltac:(rewrite opener;reflexivity)
   (payload_safe wave text _) eq_refl _)).
 unfold genuineCloser,closesLine. cbn [continued stay position complete spare pendingText].
 rewrite <-physical_read,bare_read. unfold EditRender.closes.
 cbn [bare tilde extra]. rewrite leb_refl. destruct wave;reflexivity.
Qed.
Lemma collect refs xs edge tail items:
 decodeRows refs tail=Done items ->
 decodeRows refs (map (fun t=>row t Code) xs++row edge Closing::tail)=Pending xs items.
Proof.
 intro H. induction xs;cbn [map app decodeRows];[now rewrite H|now rewrite IHxs].
Qed.
Lemma program refs wave text lang tail items :
 decodeRows refs tail=Done items ->
 decodeRows refs (intendedRows wave text lang++tail)=Done (Listing text lang::items).
Proof.
 intro H. unfold intendedRows,intendedOpening,intendedEdge.
 cbn [app]. rewrite <-app_assoc. cbn [app decodeRows].
 rewrite (collect _ _ _ _ _ H).
 unfold physical. pose proof (every_unit_covered text) as E. destruct (split text) as [x xs].
 cbn [headRow tailRows reduce role original]. rewrite BlockCodec.recover_language. now rewrite E.
Qed.
Lemma paragraph refs s tail items desired :
 regular s -> StyledPayload.output (ink (inspect refs s))=desired ->
 decodeRows refs (referenceRows beginScope tail)=Done items ->
 decodeRows refs (referenceRows beginScope (physical s++tail))=Done (Paragraph desired::items).
Proof.
 intros [N [P [K O]]] D T. rewrite just_one by exact P.
 cbn [app referenceRows]. rewrite K,O. cbn [decodeRows]. rewrite T.
 destruct s;[contradiction|]. cbn [reduce original role]. now rewrite D.
Qed.
Lemma unit refs h tail values :
 closed h ->decodeRows refs (referenceRows beginScope tail)=Done values ->
 decodeRows refs (referenceRows beginScope (physical (fragment h)++tail))=Done (logical h::values).
Proof.
 intros C T. destruct h as [f|m protect text|mode text lang|es].
 - apply paragraph;[exact C|exact (proj2 (proj2 (StyledPayload.exact_styles refs f)))|exact T].
 - apply paragraph;[exact C| |exact T].
   cbn [fragment]. rewrite (proj2 (proj2 (StyledCodeRun.exact_run m protect text refs))). reflexivity.
 - cbn [fragment]. rewrite code_follow. now apply program.
 - apply paragraph;[exact C|exact (proj2 (proj2 (StyledPayload.mixed_row refs es)))|exact T].
Qed.
Theorem round_trip refs xs:
 supported xs ->decode refs (encode xs)=Done (map logical xs).
Proof.
 induction xs as [|h t IH];intro H;[reflexivity|].
 destruct H as [C S]. specialize (IH S).
 unfold decode in *. cbn [encode map]. destruct t as [|k t].
 - rewrite append_nil,<- (append_nil (physical (fragment h))).
   apply unit;[exact C|reflexivity].
 - rewrite physical_next. apply unit;[exact C|].
   change (reduce refs (row [] Body) (decodeRows refs (referenceRows beginScope
        (physical (encode (k::t)))))=Done (map logical (k::t))).
   now rewrite IH.
Qed.
Theorem unique (refs:SourceMarkup.Attributes) x y:supported x->supported y->encode x=encode y ->
 map logical x=map logical y.
Proof.
 intros X Y E. pose proof (round_trip refs _ X) as R. rewrite E,(round_trip refs _ Y) in R.
 now injection R.
Qed.
Print Assumptions round_trip.
