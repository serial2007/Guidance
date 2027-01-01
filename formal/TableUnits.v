(* All encoded table bytes are constructed from actual strings, including
   unpaired UTF-16 units. Bounds on the publication remain in DirectPaste. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Selection Restriction Damage ScopeBoundaries FenceLexer FencedCommand
 TableWire TableDocument.
Require ClipboardDelivery TablePayload StyledCodeField InlineProgram InlineScope
 EmphasisProgram PublicProgram MathScope.
Definition input f:=match f with
 | TablePayload.Blank=>True
 | TablePayload.Span _ _ s=>encodable s
 | TablePayload.Program l c s=>encodable l /\ encodable c /\ encodable s
 | _=>encodable (TablePayload.body f) end.
Fixpoint admissible xs:Prop:=match xs with []=>True|x::t=>input (value x) /\ admissible t end.
Fixpoint ready rows:Prop:=match rows with []=>True|r::t=>admissible r /\ ready t end.
Definition valid g:=ready (head g::data g).
Lemma program_bytes l css s:
 encodable (TablePayload.program (units l) (units css) (units s)).
Proof.
 destruct (units css) as [|x xs] eqn:C;[apply ClipboardDelivery.cell_bytes|].
 unfold TablePayload.program,StyledCodeField.styledField,InlineScope.serialized.
 apply joined_bytes;[reflexivity|]. apply joined_bytes;[|reflexivity].
 apply joined_bytes.
 - unfold StyledCodeField.styledName. apply joined_bytes;[apply language_bytes|].
   apply joined_bytes;[reflexivity|]. rewrite <-C. apply ClipboardDelivery.attr_bytes_for.
 - change (encodable ((34::[62])++InlineScope.codePayload (units s))).
   apply joined_bytes;[reflexivity|apply ClipboardDelivery.payload_bytes].
Qed.
Lemma field_bytes f:input f ->encodable (TablePayload.encode f).
Proof.
 rewrite TablePayload.finished. destruct f as [|m p s|l c s|x C|x C];intro H;try exact H;[reflexivity| |].
 - change (encodable s) in H. cbn [TablePayload.body]. unfold TablePayload.span,EmphasisProgram.wrap.
   assert (A:encodable (EmphasisProgram.stars m)) by (destruct m as [[] [] []];reflexivity).
   assert (B:encodable (EmphasisProgram.deletion m)) by (destruct m as [[] [] []];reflexivity).
   apply joined_bytes;[exact B|]. apply joined_bytes;[exact A|].
   apply joined_bytes;[|now apply joined_bytes]. rewrite <-H. apply ClipboardDelivery.code_bytes.
 - destruct H as [L [M S]]. cbn [TablePayload.body]. rewrite <-L,<-M,<-S. apply program_bytes.
Qed.
Lemma repeat_bytes c n:encodable [c] ->encodable (copies n c).
Proof.
 intro H. induction n;[reflexivity|].
 change (encodable ([c]++copies n c)). now apply joined_bytes.
Qed.
Lemma columns xs:admissible xs ->encodable (MathScope.packFields (map padded xs)).
Proof.
 induction xs as [|x xs IH];[reflexivity|]. intros [A B]. cbn [MathScope.packFields map].
 apply joined_bytes.
 - unfold padded,pad,field. apply joined_bytes;[apply repeat_bytes;reflexivity|].
   apply joined_bytes;[now apply field_bytes|apply repeat_bytes;reflexivity].
 - change (encodable ([124]++MathScope.packFields (map padded xs))).
   apply joined_bytes;[reflexivity|now apply IH].
Qed.
Lemma row_bytes xs:admissible xs ->encodable (TableDocument.rowText xs).
Proof.
 intro H. rewrite padded_wire. change (encodable ([124]++MathScope.packFields (map padded xs))).
 apply joined_bytes;[reflexivity|now apply columns].
Qed.
Lemma format_bytes specs:encodable (divider specs).
Proof.
 rewrite bars. change (encodable ([124]++MathScope.packFields (map rule specs))).
 apply joined_bytes;[reflexivity|]. induction specs as [|[[n l] r] t IH];[reflexivity|].
 cbn [map MathScope.packFields]. apply joined_bytes.
 - change (encodable ([dash l]++copies (S n) 45++[dash r])).
   apply joined_bytes;[now destruct l|]. apply joined_bytes;[apply repeat_bytes;reflexivity|now destruct r].
 - change (encodable ([124]++MathScope.packFields (map rule t))). apply joined_bytes;[reflexivity|exact IH].
Qed.
Lemma series h xs:encodable h ->ready xs ->
 encodable (PublicProgram.joined LF (h::rows xs)).
Proof.
 revert h. induction xs as [|x t IH];intros h H T.
 - change (encodable (h++[])). now rewrite append_nil.
 - change (encodable (h++[LF]++PublicProgram.joined LF (TableDocument.rowText x::rows t))).
   apply joined_bytes;[assumption|]. apply joined_bytes;[reflexivity|].
   apply IH;[apply row_bytes|];apply T.
Qed.
Theorem table_bytes g:valid g ->encodable (TableDocument.encode g).
Proof.
 intros [X Y]. unfold TableDocument.encode. rewrite wire.
 change (encodable (TableDocument.rowText (head g)++[LF]++
        PublicProgram.joined LF (divider (specs g)::rows (data g)))).
 apply joined_bytes;[now apply row_bytes|]. apply joined_bytes;[reflexivity|].
 apply series;[apply format_bytes|assumption].
Qed.
Print Assumptions table_bytes.
