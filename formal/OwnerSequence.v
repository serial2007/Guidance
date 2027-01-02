(* The decoder receives a single wire without the list of expected
   owners, their lengths, fence widths or intermediate row classes.
   Ordinary paragraphs use the inline reader. Opening and closing rows
   delimit one block even if two consecutive languages are identical. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Damage ScopeBoundaries ContainerProgram ContainerScope ContainerRepairProgram ContainerRepair
 RawSource RowIntervals RetainedRows FenceProgram FenceLexer FenceWriter FencedCommand
 SourceLex SourceMarkup SourceLayers.
Require ListRead OwnerText SourceBlocks TableDocument CodeSpanProgram CodeStream AnchorStream HtmlSequence StyledPayload
 EmphasisProgram StyledCodeRun ParagraphProgram RuleOwnerProgram BlockCodec.
Inductive Part :=
 | Styled (f:HtmlSequence.Fragment)
 | Inline (m:EmphasisProgram.Marks) (protected:bool) (text:Text)
 | Program (wave:bool) (text language:Text)
 | Mixed (es:list AnchorStream.Element)
 | Grid (table:TableDocument.Grid)
 | Title (level:nat) (xs:list AnchorStream.Element)
 | Rule.
Inductive Decoded :=
 | Paragraph (body:list StyledPayload.Ink)
 | Listing (body language:Text)
 | Table (contents:TableDocument.Decoded)
 | Heading (level:nat) (body:list StyledPayload.Ink)
 | Divider
 | Item (style:nat) (prefix:Text) (depth check:nat) (continued:bool) (body:list StyledPayload.Ink)
 | Diagnostic (originalLine:Text).
Definition fragment b:=
 match b with
 | Title n xs=>OwnerText.title n xs
 | Rule=>OwnerText.lineRule
 | Grid g=>TableDocument.encode g
 | Mixed es=>AnchorStream.assemble es
 | Styled f=>HtmlSequence.wire f
 | Inline m protect text=>EmphasisProgram.wrap m (CodeSpanProgram.writeCode protect text)
 | Program wave text lang=>FenceWriter.encode text lang wave
 end.
Definition logical b:=
 match b with
 | Title n xs=>Heading n (StyledPayload.tagged [] (map AnchorStream.expected xs))
 | Rule=>Divider
 | Grid g=>Table (TableDocument.content g)
 | Mixed es=>Paragraph (StyledPayload.tagged [] (map AnchorStream.expected es))
 | Styled f=>Paragraph (StyledPayload.requested f [])
 | Inline m _ text=>Paragraph [(StyledCodeRun.desired m,AnchorStream.EmbeddedValue (CodeStream.CodeValue text))]
 | Program _ text lang=>Listing text lang end.
Definition blockKind b:=match b with
 | Title _ _=>RuleOwnerProgram.KHeading | Rule=>RuleOwnerProgram.KRule
 | Grid _=>RuleOwnerProgram.KTable
 | Program _ _ _=>RuleOwnerProgram.KCode | _=>RuleOwnerProgram.KBody end.
Definition join l r:=ParagraphProgram.between (blockKind l) (blockKind r) false 0 0 0.
Fixpoint encode xs:Text:=match xs with
 | []=>[] | b::t=>fragment b++match t with []=>[] | h::_=>join b h++encode t end end.

(* Conditions on the single physical row produced by an inline writer.
   Its syntax must not open a new list, quote or fence at top level. *)
Definition regular s := s<>[] /\ RetainedRows.plain s=true /\
 ContainerProgram.kind (ContainerProgram.scan beginScope s)=Prose /\
 ContainerProgram.next (ContainerProgram.scan beginScope s)=beginScope /\
 OwnerText.ordinary s.
Definition closed b:=match b with
 | Title n xs=>OwnerText.valid n xs
 | Rule|Grid _|Program _ _ _=>True | _=>regular (fragment b) end.
Fixpoint supported xs:Prop:=match xs with
 | []=>True | b::t=>closed b /\ supported t end.

Inductive State :=
 | Done (items:list Decoded)
 | Pending (payload:list Text) (later:list Decoded)
 | Separated (later:list Decoded)
 | Group (rows:list Row) (later:list Decoded)
 | Malformed.
(* Top-level nonempty prose rows remain pending until a boundary.
   A blank inside an active code owner cannot end a group. A table
   receives all its physical rows before any inline reader runs. *)
Definition readItem refs continued i :=
 Item (ListRead.kindOf i) (ListRead.prefix i) (ListRead.indent i) (ListRead.box i) continued
   (StyledPayload.output (ink (inspect refs (ListRead.payload i)))).
Fixpoint readItems refs (prior:option (nat*nat)) (rs:list Row) (tail:list Decoded) :=
 match rs with
 | []=>Done tail
 | r::more=>match ListRead.read (original r) with
   | None=>Malformed
   | Some i=>
     let style:=ListRead.kindOf i in let depth:=ListRead.indent i in
     let continued:=match prior with
       | Some (k,n)=>andb (Nat.eqb k style) (Nat.eqb n depth)
       | None=>false end in
     match readItems refs (Some (style,depth)) more tail with
     | Done items=>Done (readItem refs continued i::items)
     | _=>Malformed end end end.
Definition seal refs st:=
 match st with
 | Separated []=>Done []
 | Separated xs=>Done (Paragraph []::xs)
 | Group [r] t=>match ListRead.read (original r) with
   | Some i=>Done (readItem refs false i::t)
   | None=>match OwnerText.classify (original r) with
   | [l]=>let value:=StyledPayload.output (ink (inspect refs (SourceBlocks.contents l))) in
          match SourceBlocks.form l with
          | SourceBlocks.Paragraph=>Done (Paragraph value::t)
          | SourceBlocks.Heading n=>Done (Heading n value::t)
          | SourceBlocks.Rule=>Done (Divider::t)
          | _=>Malformed end
   | _=>Malformed end end
 | Group rs t=>match TableDocument.decode refs rs with
   | Some grid=>Done (Table grid::t)
   | None=>readItems refs None rs t end
 | _=>st end.
(* The first empty physical row belongs to the seam. Additional
   rows before the next block are actual empty paragraphs. *)
Definition resume st:=match st with Separated xs=>Done xs|_=>st end.
Lemma resumed st xs:resume st=Done xs ->st=Done xs \/st=Separated xs.
Proof. destruct st;cbn [resume];intros H;try discriminate;injection H as ->;auto. Qed.
Definition reduce refs r rest :=
 match role r,resume rest with
 | Body,_=>match original r with
     | []=>match seal refs rest with Done xs=>Separated xs|_=>Malformed end
     | _=>match resume rest with
       | Done t=>Group [r] t
       | Group rs t=>Group (r::rs) t
       | _=>Malformed end end
 | ErrorRow,_=>match seal refs rest with
     | Done xs=>Done (Diagnostic (original r)::xs) | _=>Malformed end
 | Closing,Done t=>Pending [] t
 | Code,Pending xs t=>Pending (original r::xs) t
 | Opening,Pending (x::xs) t=>match BlockCodec.header (original r) with
    | Some (_,lang)=>Done (Listing (flatten (rows x xs)) lang::t)
    | None=>Malformed end
 | _,_=>Malformed end.
Fixpoint decodeRows refs xs:=match xs with
 | []=>Done [] | r::t=>reduce refs r (decodeRows refs t) end.
Definition decode refs raw:=seal refs (decodeRows refs (referenceRows beginScope (physical raw))).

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
 resume (decodeRows refs tail)=Done items ->
 decodeRows refs (map (fun t=>row t Code) xs++row edge Closing::tail)=Pending xs items.
Proof.
 intro H. induction xs;cbn [map app decodeRows].
 - destruct (resumed _ _ H) as [-> | ->];reflexivity.
 - now rewrite IHxs.
Qed.
Lemma program refs wave text lang tail items :
 resume (decodeRows refs tail)=Done items ->
 decodeRows refs (intendedRows wave text lang++tail)=Done (Listing text lang::items).
Proof.
 intro H. unfold intendedRows,intendedOpening,intendedEdge.
 cbn [app]. rewrite <-app_assoc. cbn [app decodeRows].
 rewrite (collect _ _ _ _ _ H).
 unfold physical. pose proof (every_unit_covered text) as E. destruct (split text) as [x xs].
 cbn [headRow tailRows reduce resume role original]. rewrite BlockCodec.recover_language. now rewrite E.
Qed.
Lemma paragraph refs s tail items desired :
 regular s -> StyledPayload.output (ink (inspect refs s))=desired ->
 resume (decodeRows refs (referenceRows beginScope tail))=Done items ->
 seal refs (decodeRows refs (referenceRows beginScope (physical s++tail)))=Done (Paragraph desired::items).
Proof.
 intros [N [P [K [O A]]]] D T. rewrite just_one by exact P.
 cbn [app referenceRows]. rewrite K,O. cbn [decodeRows]. destruct (resumed _ _ T) as [-> | ->].
 all:destruct s;[contradiction|];cbn [seal reduce resume original role];rewrite (ListRead.plain _ O),(OwnerText.prose_read _ A);cbn [SourceBlocks.form SourceBlocks.contents];now rewrite D.
Qed.
Lemma gather refs xs suffix result:
 TableDocument.pipe_rows xs -> xs<>[] -> resume (decodeRows refs suffix)=Done result ->
 decodeRows refs (map TableDocument.wrap xs++suffix)=Group (map TableDocument.wrap xs) result.
Proof.
 induction xs as [|x xs IH];intros H N D;[contradiction|]. destruct H as [[t ->] K].
 cbn [map app decodeRows]. destruct xs as [|k ks].
 - cbn [map app]. destruct (resumed _ _ D) as [-> | ->];reflexivity.
 - rewrite IH by (assumption || discriminate). reflexivity.
Qed.
Lemma grid refs g tail items:
 resume (decodeRows refs (referenceRows beginScope tail))=Done items ->
 seal refs (decodeRows refs (referenceRows beginScope
    (physical (TableDocument.encode g)++tail)))=Done (Table (TableDocument.content g)::items).
Proof.
 intro D.
 assert (P:TableDocument.pipe_rows (physical (TableDocument.encode g))).
 { unfold TableDocument.encode. rewrite TableDocument.as_lines. apply TableDocument.all_pipes. }
 rewrite TableDocument.scan_rows by exact P. rewrite (gather _ _ _ _ P (@RowIntervals.nonempty _) D).
 pose proof (TableDocument.standalone refs g) as H.
 unfold TableDocument.encode in *. rewrite TableDocument.as_lines in H|-*.
 cbn [TableDocument.lines map seal] in H|-*. now rewrite H.
Qed.
Lemma outer_row refs s tail values :
 s<>[] ->RetainedRows.plain s=true ->
 ContainerProgram.scan beginScope s=view Prose (pos s 0 0) beginScope ->
 resume (decodeRows refs (referenceRows beginScope tail))=Done values ->
 decodeRows refs (referenceRows beginScope (physical s++tail))=Group [row s Body] values.
Proof.
 intros N P K T. rewrite just_one by exact P. cbn [app referenceRows].
 rewrite K. cbn [kind next decodeRows]. destruct s;[contradiction|]. destruct (resumed _ _ T) as [-> | ->];reflexivity.
Qed.
Lemma unit refs h tail values :
 closed h ->resume (decodeRows refs (referenceRows beginScope tail))=Done values ->
 seal refs (decodeRows refs (referenceRows beginScope (physical (fragment h)++tail)))=Done (logical h::values).
Proof.
 intros C T. destruct h as [f|m protect text|mode text lang|es|g|n xs|].
 - apply paragraph;[exact C|exact (proj2 (proj2 (StyledPayload.exact_styles refs f)))|exact T].
 - apply paragraph;[exact C| |exact T].
   cbn [fragment]. rewrite (proj2 (proj2 (StyledCodeRun.exact_run m protect text refs))). reflexivity.
 - cbn [fragment]. rewrite code_follow. now rewrite (program _ _ _ _ _ _ T).
 - apply paragraph;[exact C|exact (proj2 (proj2 (StyledPayload.mixed_row refs es)))|exact T].
 - now apply grid.
 - destruct (OwnerText.heading_shape _ _ C) as [N [P K]].
   cbn [fragment]. rewrite (outer_row _ _ _ _ N P K T). cbn [seal original].
   rewrite (ListRead.plain _ (f_equal ContainerProgram.next K)),(OwnerText.heading_read _ _ C). cbn [SourceBlocks.form SourceBlocks.contents].
   rewrite (proj2 (proj2 (StyledPayload.mixed_row refs xs))). reflexivity.
 - cbn [fragment]. rewrite (outer_row refs OwnerText.lineRule tail values ltac:(discriminate) eq_refl OwnerText.ruler_shape T).
   reflexivity.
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
   change (resume (reduce refs (row [] Body) (decodeRows refs (referenceRows beginScope
        (physical (encode (k::t))))))=Done (map logical (k::t))).
   unfold reduce. cbn [role original]. now rewrite IH.
Qed.
Theorem unique (refs:SourceMarkup.Attributes) x y:supported x->supported y->encode x=encode y ->
 map logical x=map logical y.
Proof.
 intros X Y E. pose proof (round_trip refs _ X) as R. rewrite E,(round_trip refs _ Y) in R.
 now injection R.
Qed.
Print Assumptions round_trip.
