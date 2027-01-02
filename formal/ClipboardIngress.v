(* The reference claims precede the Qt import. Each is indexed by the
   field in the incoming markup. The reader can return arbitrary slots,
   including a different cell, repeated labels or no slots at all. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Selection Restriction Damage ScopeBoundaries PasteProgram ClipboardTransferProgram.
Require OwnerPath OwnerReplay CodeStream CodeSpan CodePayload CodeSpanProgram
 SourceMarkup SourceLex FencedCommand FenceWriter ContainerProgram RawSource
 SourceRows FenceLexer Clipboard WebFormulaProgram InlineScope BlockCodec CodeCell Bridge.

Lemma same_field x y:address x y=true <-> x=y.
Proof.
 destruct x as [a b c],y as [d e f].
 unfold address. cbn [grid row column]. rewrite !andb_iff.
 split.
 - intros [[A B] C]. apply eqb_true in A,B,C. now subst.
 - intro E. injection E as -> -> ->. now rewrite !self_equal.
Qed.

Definition represents (c d:Claim):Prop :=
 owner c=owner d /\ fenced c=fenced d /\ data c=data d /\
 (fenced c=true -> language c<>[] -> language c=language d).

Inductive Same : list Claim->list Claim->Prop :=
 | same_nil : Same [] []
 | same_next c d cs ds:represents c d ->Same cs ds -> Same (c::cs) (d::ds).

Definition positioned (token:nat->Text) i c s :=
 tag s=token i /\ location s=owner c /\ (fenced c=true ->head s=true /\ tail s=true).

Definition sites (xs:list Region):=flat_map (fun r=>match r with Pending s=>[s]|_=>[] end) xs.
Definition codes (xs:list Region):=flat_map (fun r=>match r with Installed c=>[c]|_=>[] end) xs.
Definition untouched (xs:list Region):=flat_map (fun r=>match r with Outside x=>[x]|_=>[] end) xs.
Definition expected c:=claim (owner c) (fenced c) (data c) (if fenced c then language c else []).
Definition origins xs:=map expected xs.

(* The external contract is on typed occurrences, not on displayed
   characters. This counter-condition catches simultaneous erasure from
   source and screen, even for a single cell and unchanged text. *)
Definition readCode (r:Region):=match r with
 | Installed c=>[(owner c,fenced c,data c)] | _=>[] end.
Definition meaning c:=(owner c,fenced c,data c).

(* The payload below is the claim of that rank, not a body supplied by
   the spelling writer. Prose on the right can contain arbitrary markup.
   A touching tick is handled by the stream seam theorem below. *)

Definition item (protect:bool) c:=CodeStream.Snippet protect (data c).

(* Language recognition can affect only the text before a separately
   delimited child. Its contents participate in neither the test nor
   the construction of the label. *)
Definition titled one clean heading standalone labelled known same (pre body post:Text) :=
 if caption one clean heading standalone labelled known same
 then (if labelled then None else Some pre,body)
 else (None,pre++body++post).

(* The fragment path closes a fence, but omits final separators. An
   ordinary trailing blank must be carried by the structural writer.
   A table exit is supplied by the table unless a suffix shares it. *)
