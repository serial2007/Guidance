(* One link may have arbitrary alternating text, formulas, images and
   code. A label unit and an object remain distinguishable even if their
   visible glyphs and all their delimiter characters coincide. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rank SourceLex SourceMarkup SourceLayers
 AuthoringProgram LinkLabel CodeSpanProgram CodePayload CodeSpan CodeStream
 AnchorWireProgram AnchorFrame AnchorUnit AnchorObjects.
Inductive Element := Unit (c:nat) | Inner (p:Part).
Inductive Value := Literal (c:nat) | EmbeddedValue (value:Data).
Definition expected e :=
 match e with Unit c=>Literal c | Inner p=>EmbeddedValue (logical p) end.
Definition piece e :=
 match e with Unit c=>labelUnit c | Inner p=>encode (frame p) end.
Definition readValue t :=
 match instruction t with
 | TextRun chars=>map Literal chars
 | _=>map EmbeddedValue (readPart t) end.
Fixpoint assemble es :=
 match es with []=>[] | e::xs=>stitch (piece e) (assemble xs) end.
Fixpoint appendAll out es :=
 match es with []=>out | e::xs=>appendAll (stitch out (piece e)) xs end.
Lemma forward es : forall out,appendAll out es=stitch out (assemble es).
Proof.
 induction es;intro out;[symmetry;apply stitch_nil|].
 cbn [appendAll assemble]. now rewrite IHes,stitch_assoc.
Qed.
Lemma unit_tail c : ends (labelUnit c)=false.
Proof.
 destruct (unit_frame c) as [_ N]. rewrite <-(any_rev _ _) in N.
 unfold ends,begins. destruct (reverseText _) as [|x xs];[reflexivity|].
 apply AttributeCodec.no_or in N as [N _]. now rewrite mirror_tick in N.
Qed.
Lemma unit_join c t : joins (labelUnit c) t=false.
Proof. now rewrite join_edges,unit_tail. Qed.
Lemma safe_sequence es : safeLabel (assemble es).
Proof.
 induction es as [|[c|p] xs IH];[apply finished,nothing| |now apply framed_step].
 cbn [assemble piece]. unfold stitch. rewrite unit_join. apply before;[|exact IH].
 apply flat_label,unit_frame.
Qed.

Lemma raw_item refs prior e t : noOpen t ->
 let raw:=piece e in let tail:=if joins raw t then separator++t else t in
 raw<>[] /\ exists action,
 nextToken refs prior (raw++tail)=take (length raw) action /\
 readValue (tokenAt raw action)=[expected e].
Proof.
 intro O. destruct e as [c|p].
 - cbn [piece]. rewrite unit_join. split;[apply enough|].
   exists (TextRun [c]). split;[now apply encoded_unit|reflexivity].
 - destruct (read_one refs prior (frame p) t) as [N [action [E K]]].
   split;[assumption|]. exists action. split;[exact E|].
   rewrite logical_frame in K.
   cbn [piece expected]. unfold readValue. cbn [instruction].
   destruct action;try solve [now rewrite K]. destruct p;discriminate.
Qed.

Definition write path title es := wrapLink (appendAll [] es) path title.
Definition decode refs raw :=
 match tokens refs raw with
 | t::[]=>match instruction t with
    | LinkText label url name=>Some (url,name,flat_map readValue (tokens refs label))
    | _=>None end
 | _=>None end.
