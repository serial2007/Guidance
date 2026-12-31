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

Lemma sequence_lex refs es : forall fuel prior,
 length (assemble es)<=fuel ->
 flat_map readValue (lex fuel refs prior (assemble es))=map expected es.
Proof.
 induction es as [|e xs IH];intros fuel prior H;[now destruct fuel|].
 destruct (raw_item refs prior e (assemble xs) (proj1 (safe_sequence xs))) as [N [action [E K]]].
 cbn [assemble] in H |- *. unfold stitch in H |- *.
 destruct (joins (piece e) (assemble xs)) eqn:J.
 - destruct fuel as [|n];[destruct (piece e);[contradiction|inversion H]|].
   rewrite (@take_one _ _ n _ _ _ N E). cbn [flat_map]. rewrite K.
   pose proof (@remaining _ _ _ N H) as R.
   destruct n as [|n];[inversion R|].
   rewrite (@take_one _ _ n separator (assemble xs) comment ltac:(discriminate) (silent _ _ _)).
   cbn [flat_map]. rewrite IH;[reflexivity|exact (@remaining separator _ n ltac:(discriminate) R)].
 - destruct fuel as [|n];[destruct (piece e);[contradiction|inversion H]|].
   rewrite (@take_one _ _ n _ _ _ N E). cbn [flat_map]. rewrite K,IH;[reflexivity|exact (@remaining _ _ _ N H)].
Qed.

Definition write path title es := wrapLink (appendAll [] es) path title.
Definition decode refs raw :=
 match tokens refs raw with
 | t::[]=>match instruction t with
    | LinkText label url name=>Some (url,name,flat_map readValue (tokens refs label))
    | _=>None end
 | _=>None end.
Theorem complete_link refs path title es :
 decode refs (write path title es)=Some (path,title,map expected es).
Proof.
 unfold write. rewrite forward. change (decode refs (wrapLink (assemble es) path title)=Some (path,title,map expected es)).
 set (w:=wrapLink (assemble es) path title).
 assert (N:w<>[]) by discriminate.
 pose proof (decode_outer refs None path title _ [] (safe_sequence es)) as E.
 fold w in E.
 destruct (length w) as [|k] eqn:L;[destruct w;[contradiction|discriminate]|].
 assert (P:tokens refs w=[tokenAt w (LinkText (assemble es) path title)]).
 { unfold tokens. rewrite L. rewrite <-L in E. pose proof (@take_one refs None k w [] _ N E) as Q.
   rewrite ScopeBoundaries.append_nil in Q. now destruct k. }
 unfold decode. rewrite P. cbn [instruction]. unfold tokens. now rewrite sequence_lex by constructor.
Qed.
Theorem unique_link path title es other name xs :
 write path title es=write other name xs ->
 path=other /\ title=name /\ map expected es=map expected xs.
Proof.
 intro E. pose proof (complete_link [] path title es) as K.
 rewrite E,complete_link in K. injection K. auto.
Qed.
Print Assumptions complete_link.
Print Assumptions unique_link.
