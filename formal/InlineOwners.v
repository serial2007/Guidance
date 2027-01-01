(* No precomputed lexical classification is needed for an inline code
   paragraph. Even markup-looking first units cannot start a block. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Damage ScopeBoundaries SourceLex ContainerProgram FenceProgram FenceLexer
 RetainedRows CodeSpanProgram CodePayload CodeSpan EmphasisProgram OwnerSequence SpanRow.
Require InlineScope.

Theorem inline_closed m protect s :closed (Inline m protect s).
Proof.
 destruct (not_an_opener m s protect) as [A [B C]].
 split;[exact A|]. split;[apply marks_plain,inline_plain|]. split;[exact B|]. split;[exact C|apply OwnerText.span_prose].
Qed.

(* The input type carries no widths, line classifications, observed
   parse result or expected spelling. Styled rows have an explicit
   boundary condition. Both code cases accept every QString. *)
Require OwnerText ParagraphProgram TableDocument TableUnits ClipboardDelivery FencedCommand HtmlSequence SourceMarkup AnchorStream.
Inductive Entry :=
 | Span (m:Marks) (protect:bool) (s:string)
 | Block (wave:bool) (body language:string)
 | TitleRow (n:nat) (xs:list AnchorStream.Element)
      (shape:OwnerText.valid n xs) (bytes:FencedCommand.encodable (AnchorStream.assemble xs))
 | Ruler
 | Matrix (g:TableDocument.Grid) (bytes:TableUnits.valid g)
 | Rich (f:HtmlSequence.Fragment)
        (top:regular (HtmlSequence.wire f))
        (characters:FencedCommand.encodable (HtmlSequence.wire f))
 | Protected (es:list AnchorStream.Element)
        (top:regular (AnchorStream.assemble es))
        (characters:FencedCommand.encodable (AnchorStream.assemble es)).
Definition part e:=match e with
 | Span m p s=>Inline m p (units s)
 | Block w b l=>Program w (units b) (units l)
 | TitleRow n xs _ _=>Title n xs
 | Ruler=>Rule
 | Matrix g _=>Grid g
 | Rich f _ _=>Styled f
 | Protected es _ _=>Mixed es end.
Definition wire es:=encode (map part es).
Definition content es:=map logical (map part es).

Lemma entry_closed e:closed (part e).
Proof. destruct e;[apply inline_closed|exact I|assumption|exact I|exact I|assumption|assumption]. Qed.
Lemma all_closed es:supported (map part es).
Proof. induction es;[exact I|exact (conj (entry_closed _) IHes)]. Qed.
Lemma heading_units n xs:FencedCommand.encodable (AnchorStream.assemble xs) ->
 FencedCommand.encodable (OwnerText.title n xs).
Proof.
 intro E. unfold OwnerText.title,ParagraphProgram.heading.
 apply FencedCommand.joined_bytes.
 - clear. induction n;[reflexivity|].
   change (FencedCommand.encodable ([35]++ParagraphProgram.repeatChar 35 n)).
   apply FencedCommand.joined_bytes;[reflexivity|assumption].
 - change (FencedCommand.encodable ([32]++AnchorStream.assemble xs)).
   apply FencedCommand.joined_bytes;[reflexivity|assumption].
Qed.
Lemma entry_units e:FencedCommand.encodable (fragment (part e)).
Proof.
 destruct e as [m p s|w b l|n xs H X| |g G|f C E|es C E].
 all:try solve [apply FencedCommand.block_units|now apply heading_units|reflexivity|now apply TableUnits.table_bytes|exact E].
 cbn [part fragment]. unfold wrap.
 assert (A:FencedCommand.encodable (stars m)) by (destruct m as [[] [] []];reflexivity).
 assert (B:FencedCommand.encodable (deletion m)) by (destruct m as [[] [] []];reflexivity).
 apply FencedCommand.joined_bytes;[exact B|]. apply FencedCommand.joined_bytes;[exact A|].
 apply FencedCommand.joined_bytes;[apply ClipboardDelivery.code_bytes|]. now apply FencedCommand.joined_bytes.
Qed.
Theorem wire_units es:FencedCommand.encodable (wire es).
Proof.
 unfold wire. induction es as [|e t IH];[reflexivity|]. cbn [map encode].
 apply FencedCommand.joined_bytes;[apply entry_units|]. destruct t;[reflexivity|].
 apply FencedCommand.joined_bytes;[unfold join;destruct (part e),(part e0);reflexivity|exact IH].
Qed.
Theorem any_sequence refs es:decode refs (wire es)=Done (content es).
Proof. apply round_trip,all_closed. Qed.
Print Assumptions inline_closed.
Print Assumptions any_sequence.
