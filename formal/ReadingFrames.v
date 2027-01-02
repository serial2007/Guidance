(* Ruby anchors are trace events, not a raw substring search. The
   base and the reading have separate lexical scopes. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance Bridge
 Selection Restriction Damage SourceLex SourceMarkup AuthoringProgram CodeCell
 InlineProgram CallbackProgram ParserBytesProgram ParserBytes ParserPositions
 StyledWireProgram HtmlFields ReadingKernel ReadingProgram.
Require DelimiterCuts HtmlSequence AttributeCodec LinkLabel ScopeBoundaries.
Set Implicit Arguments.

Lemma text_identity a b : SourceLex.same a b=true -> a=b.
Proof.
 revert b. induction a as [|x a IH];intros [|y b];try reflexivity;try discriminate.
 cbn [SourceLex.same]. destruct (Nat.eqb x y) eqn:E;[|discriminate].
 apply eqb_true in E. now intros H;rewrite E,(IH _ H).
Qed.

Fixpoint all_equal (a:Group) xs :=
 match xs with []=>True | b::t=>a=b /\ all_equal a t end.
