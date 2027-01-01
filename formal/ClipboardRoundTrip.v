(* A code occurrence has one structural address. Markup for a public
   HTML carrier and markup for storage use distinct escaping rules.
   No premise equates the text seen by the two readers. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Selection Restriction Damage ScopeBoundaries ClipboardTransferProgram ClipboardIngress.
Require SourceMarkup CodeCell CodeSpan CodePayload CodeSpanProgram BlockCodec FenceWriter
 InlineProgram Native CommandProgram ClipboardCommit InlineScope.

Definition htmlUnit c:Text:=
 match c with
 | 34 | 38 | 60 | 62=>InlineProgram.encodeCodeUnit c
 | _=>[c] end.
Lemma once:CodeCell.singlePass htmlUnit.
Proof. intros c rest n. do 63 (destruct c as [|c];[reflexivity|]). reflexivity. Qed.
Definition htmlText s:=flat_map htmlUnit s.
Theorem literal_text s:SourceMarkup.entities (htmlText s)=s.
Proof. apply CodeCell.every_atom,once. Qed.

(* UTF-16 after line-ending normalization. Inline line breaks are BR
   events. The host HTML parser is not permitted to decode text twice. *)
Inductive Node:=Characters (escaped:Text) | Break.
Definition publicNode c:=if Nat.eqb c LF then Break else Characters (htmlUnit c).
Definition readNode n:=match n with Break=>[LF] | Characters v=>SourceMarkup.entities v end.
Lemma inline_text s :flat_map readNode (map publicNode s)=s.
Proof.
 induction s as [|x t IH];[reflexivity|].
 cbn [map flat_map]. rewrite IH. unfold publicNode. destruct (Nat.eqb x LF) eqn:E.
 - apply eqb_true in E. now subst.
 - pose proof (literal_text [x]) as H. unfold htmlText in H.
   cbn [flat_map] in H. rewrite append_nil in H. cbn [readNode]. now rewrite H.
Qed.

Inductive Carrier:=
 | Pre (place:Field) (info text:Text)
 | Inline (place:Field) (children:list Node).
Definition expose c:=
 if fenced c then Pre (owner c) (htmlText (language c)) (htmlText (data c))
 else Inline (owner c) (map publicNode (data c)).
Definition extract part:=
 match part with
 | Pre f tag text=>claim f true (SourceMarkup.entities text) (SourceMarkup.entities tag)
 | Inline f nodes=>claim f false (flat_map readNode nodes) [] end.
Theorem round_trip c:extract (expose c)=expected c.
Proof.
 unfold expose,expected. destruct (fenced c);cbn [extract].
 - now rewrite !literal_text.
 - now rewrite inline_text.
Qed.
Lemma normalized c:expected (expected c)=expected c.
Proof. unfold expected. cbn [fenced owner data language]. now destruct (fenced c). Qed.
Definition received xs:=map extract (map expose xs).
Lemma receive_all xs:received xs=origins xs.
Proof.
 unfold received,origins. induction xs;[reflexivity|]. cbn [map]. now rewrite round_trip,IHxs.
Qed.
Theorem recover token i parts claims :
 codes parts=[] ->accept token i (received claims) (sites parts)=true ->
 let after:=reverseInstall (received claims) parts in
 codes after=origins claims /\ sites after=[] /\ untouched after=untouched parts.
Proof.
 intros H A. destruct (restore token parts i _ H A) as [V M]. split;[|exact M].
 rewrite V,receive_all. unfold origins. clear. induction claims;[reflexivity|].
 cbn [map]. now rewrite normalized,IHclaims.
Qed.

(* The ordinary Markdown reader sees just the emitted bytes. In a
   table the field reader consumes the code-cell representation. An
   inline span is read at its actual seam with the following markup. *)
Definition storage (protect wave:bool) c:=
 if fenced c then
   if Nat.eqb (grid (owner c)) 0
   then FenceWriter.encode (data c) (language c) wave
   else CodeCell.writeField (language c) (data c)
 else CodeSpanProgram.writeCode protect (data c).
Definition retrieved wave c text:Prop:=
 if fenced c then
   if Nat.eqb (grid (owner c)) 0 then
     BlockCodec.readBlock text=Some (BlockCodec.data wave (language c) (data c))
   else CodeCell.readField text=Some (language c,data c)
 else forall refs prior rest,CodePayload.begins rest=false ->
   SourceMarkup.nextToken refs prior (text++rest)=SourceMarkup.take (length text) (SourceMarkup.CodeRun (data c)).
Lemma retrieves protect wave c:retrieved wave c (storage protect wave (expected c)).
Proof.
 unfold retrieved,storage,expected. cbn [owner language fenced data]. destruct (fenced c).
 - destruct (Nat.eqb _ _);[apply BlockCodec.full_block|apply CodeCell.field_round_trip].
 - intros. now apply CodeSpan.code_round_trip.
Qed.

Theorem published token i parts claims above c below protect wave limit l old r pre post left a b right x y :
 codes parts=[] ->accept token i (received claims) (sites parts)=true ->
 claims=above++c::below ->
 exists actual,
 firstn 1 (skipn (length above) (codes (reverseInstall (received claims) parts)))=[actual] /\
 owner actual=owner c /\ data actual=data c /\ fenced actual=fenced c /\
 let piece:=storage protect wave actual in
 let value:=ClipboardCommit.wire pre post left a b right x y piece in
 let s:=l++old++r in let result:=l++value++r in
 length s<=limit ->length result<=limit ->
 Native.seam s (length l)=true ->Native.seam s (length l+length old)=true ->
 CommandProgram.publishPayload limit s (length l) (length l+length old) value=Some result /\
 retrieved wave c (selected result (length (l++pre++pad left a b)) (length piece)).
Proof.
 intros H A E. rewrite (proj1 (recover token i parts claims H A)),E. exists (expected c).
 split.
 - unfold origins. rewrite InlineScope.map_concat,<-(@map_length _ _ expected above).
   generalize (map expected above). clear. induction l;[reflexivity|exact IHl].
 - split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
   intros piece value s result L R X Y.
   destruct (ClipboardCommit.granted limit l old r pre post left a b right x y piece L R X Y) as [P D].
   split;[exact P|]. unfold result,s,value. rewrite D. apply retrieves.
Qed.
Print Assumptions published.
Print Assumptions round_trip.
