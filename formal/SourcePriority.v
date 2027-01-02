(* A single ordered choice at a cursor not already owned by a block.
   This is the contract against which the C++ enum dispatch is checked.
   No pair of independent recognizers can both consume the same prefix. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Rendering Balance StringEditor MarkdownGrammar SourceLex SourceMarkup SourceBlocks
  SourceLayers SourceWindow SourceDisplay SourceReport RawSource InlineProgram
  MathKernel MathProgram ContainerProgram ContainerRepairProgram ScopeProgram
  ScopeNative Scopes ScopeBoundaries StableRejoin PasteProgram.

(* A malformed cell and a complete code owner are classified independently
   of errors at any other rank, even if a distant delimiter points into it. *)

(* What the external comparison is actually observing. The executable
   computes the incremental row classifier, not a stored test transcript. *)
Definition observeFrame frame_ :=
 let entries:=resolved (sections frame_) (masks (decisions frame_)) in
 summary entries::diagnostics entries [].

(* A client choosing the single raster representation cannot take away
   the independent file offer. A plain-text-only command bypasses both. *)

(* The caller does not have to supply a successful prefix decomposition.
   Recover one from the ordered dispatch, including its catch-all. *)
Definition earliest (c next:nat) (winner:Lead) :=
 exists before after,priority=before++winner::after /\
   any (fun h=>admits h c next) before=false /\ admits winner c next=true.
Lemma choose_witness xs c next :
 let order:=xs++[PlainUnit] in
 exists before after,order=before++choose order c next::after /\
   any (fun h=>admits h c next) before=false /\ admits (choose order c next) c next=true.
Proof.
 induction xs as [|x xs IH];cbn zeta.
 - exists [],[]. repeat split.
 - cbn [app choose]. destruct (admits x c next) eqn:A.
   + exists [],(xs++[PlainUnit]). repeat split;assumption.
   + destruct IH as [l [r [E [F G]]]]. exists (x::l),r.
     split;[cbn [app];f_equal;exact E|]. cbn [any]. now rewrite A,F.
Qed.
Theorem actual_priority c tail : earliest c (peek tail) (lexicalStart c tail).
Proof.
 unfold lexicalStart. rewrite first_applicable.
 exact (choose_witness (LineStart::HtmlStart::CodeStart::ImageStart::LabelStart::
          DestinationStart::MathStart::EscapeStart::EmphasisStart::FieldEdge::[]) c (peek tail)).
Qed.
