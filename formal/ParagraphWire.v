(* The DTD of an authored heading, list or quote is outside the lettering
   runs. Index one is never assumed to be the first item in a list. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance Bridge
 Restriction Selection SparseReplay Metadata BoundarySearch ContainerProgram RuleOwnerProgram
 SourceLex ParagraphKernel ParagraphProgram.
Require ImageTarget InlineScope SourceBlocks.
Set Implicit Arguments.

Lemma run_hashes n payload : equalRun 35 (heading n payload)=n.
Proof. induction n;[reflexivity|exact (f_equal S IHn)]. Qed.
Lemma heading_title n payload : skipn n (heading n payload)=32::payload.
Proof. induction n;[reflexivity|exact IHn]. Qed.
