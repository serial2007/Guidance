(* A code occurrence has one structural address. Markup for a public
   HTML carrier and markup for storage use distinct escaping rules.
   No premise equates the text seen by the two readers. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Selection Restriction Damage ScopeBoundaries ClipboardTransferProgram ClipboardIngress.
Require SourceMarkup CodeCell CodeSpan CodePayload CodeSpanProgram BlockCodec FenceWriter InlineProgram Native CommandProgram InlineScope.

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

Definition received xs:=map extract (map expose xs).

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
