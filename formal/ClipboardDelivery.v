(* Follow a single selected occurrence through the typed HTML carrier,
   placement, UTF-16 encoder, actual source command, read-back, undo,
   redo and the next sequence of inputs. The inserted substring and
   expected value are computed from the same incoming occurrence. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance Selection Restriction Damage ScopeBoundaries SourceCall FencedCommand LocalRows LiveEdit EditSpecification EditClosure ClipboardTransferProgram ClipboardIngress ClipboardRoundTrip.
Require CodeSpanProgram CodeCell FenceProgram FenceWriter InlineScope
 LinkWireProgram ImageLabelProgram ImageLabel AttributeNumber InlineProgram Native
 RenderModel SourceDisplay UnifiedEdit.

Lemma text_units s:encodable (units s).
Proof. unfold encodable. now rewrite exact_string. Qed.
Lemma digit_bytes ds:ImageLabel.digits ds ->encodable ds.
Proof.
 induction ds as [|c t IH];[reflexivity|]. intros [D T].
 change (encodable ([c]++t)). apply joined_bytes;[|auto].
 do 58 (destruct c;[try discriminate;reflexivity|]). discriminate.
Qed.
Lemma attr_bytes_for title s:encodable (LinkWireProgram.attribute title false (units s)).
Proof.
 induction s as [|ch t IH];[reflexivity|].
 change (encodable (LinkWireProgram.attrUnit title false (unit ch)++
       LinkWireProgram.attribute title false (units t))).
 apply joined_bytes;[|exact IH]. unfold LinkWireProgram.attrUnit.
 destruct (LinkWireProgram.quoteAttribute (unit ch) title false) eqn:E.
 - destruct (AttributeNumber.quoted_atom _ _ _ E) as [ds [P [K _]]]. rewrite P.
   apply joined_bytes;[reflexivity|]. apply joined_bytes;[apply digit_bytes,K|reflexivity].
 - change (encodable (units (String ch EmptyString))). apply text_units.
Qed.
Lemma attr_bytes s:encodable (LinkWireProgram.attribute false false (units s)).
Proof. apply attr_bytes_for. Qed.
Lemma code_bytes protect s:encodable (CodeSpanProgram.writeCode protect (units s)).
Proof.
 assert (P:encodable (CodeSpanProgram.payload protect (units s))).
 { unfold CodeSpanProgram.payload. destruct (CodeSpanProgram.protectCode _ _);[|apply text_units].
   apply joined_bytes;[reflexivity|apply joined_bytes;[apply attr_bytes|reflexivity]]. }
 unfold CodeSpanProgram.writeCode. cbv zeta. set (text:=CodeSpanProgram.payload _ _).
 assert (K:encodable (CodeSpanProgram.fence text)).
 { unfold CodeSpanProgram.fence. destruct (SourceLex.any _ text);reflexivity. }
 apply joined_bytes;[exact K|]. apply joined_bytes;[|exact K].
 unfold CodeSpanProgram.insideCode. destruct (CodeSpanProgram.padding _);[|exact P].
 change (encodable ([32]++text++[32])). apply joined_bytes;[reflexivity|].
 now apply joined_bytes;[exact P|reflexivity].
Qed.
Lemma payload_bytes s:encodable (InlineScope.codePayload (units s)).
Proof.
   assert (K:forall c,unit (decodeUnit c)=c ->encodable (InlineProgram.encodeCodeUnit c)).
   { intro c. do 125 (destruct c;[intros;reflexivity|]).
     intro H. apply (f_equal (fun k=>[k])) in H. exact H. }
   induction s as [|ch t IH];[reflexivity|].
   change (encodable (InlineProgram.encodeCodeUnit (unit ch)++InlineScope.codePayload (units t))).
   apply joined_bytes;[apply K;now rewrite roundtrip_unit|exact IH].
Qed.
Lemma cell_bytes lang s:encodable (CodeCell.writeField (units lang) (units s)).
Proof.
 pose proof (payload_bytes s) as E.
 unfold CodeCell.writeField,InlineScope.serialized. apply joined_bytes;[reflexivity|].
 apply joined_bytes;[|reflexivity]. apply joined_bytes;[apply language_bytes|].
 change (encodable ((34::[62])++InlineScope.codePayload (units s))).
 apply joined_bytes;[reflexivity|assumption].
Qed.
Definition authored f block (text lang:string):=claim f block (units text) (units lang).
Lemma storage_bytes protect wave f block text lang:
 encodable (storage protect wave (expected (authored f block text lang))).
Proof.
 unfold storage,expected,authored. cbn [data owner fenced language].
 destruct block;[destruct (Nat.eqb _ _);[apply block_units|apply cell_bytes]|apply code_bytes].
Qed.

Definition surround (pre post:string) text :=concatenate pre (concatenate (asString text) post).
Lemma interior_wire pre post text :encodable text ->
 units (surround pre post text)=units pre++text++units post.
Proof. intro H. unfold surround. rewrite !concatenate_units. now rewrite H. Qed.
