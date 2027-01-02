(* One structural command covers the empty rule header and the
   surviving paragraph. The inverse is computed by the concrete
   fragment replay, including the marker/style and origin identity. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations StringEditor Rank Balance Restriction NativeEdit FragmentState FragmentProgram AuthoringProgram RuleProgram RuleOwnerProgram.
Require MarkerPaint FrameProgram FrameLifetime PaintPassProgram SourceBlocks QtDelivery SeamReparse.

Definition divider style face :=paragraphOf style (headerStyle face RootBreak) [].
Lemma min_exact a b : a<=b -> Nat.min a b=a.
Proof.
 revert b. induction a;intros [|b] H;try reflexivity;[inversion H|].
 cbn. now rewrite IHa by now apply le_S_n.
Qed.

(* The command stores the source width, not the width of a structural
   paragraph. Undo turns the restored text into escaped punctuation. *)

(* A visible rule has exactly one native owner on a stable projected
   frame. In particular the overlay cannot introduce a second one. *)
