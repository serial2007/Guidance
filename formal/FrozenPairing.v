(* The transaction and the local re-pairing reader consume the same
   ordered changes. Both interpretations start on the immutable source.
   Authoring the owner list is a separate obligation. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Native StringEditor NativeEdit Selection
  Rank Rendering Balance Restriction Damage Reload Outside SourceCallProgram
  SourceCall BlockWriteProgram EditedProgram EditedBlocks OwnerPath OwnerReplay
  UnifiedPairing.
Set Implicit Arguments.

Fixpoint ranges (bs:list OwnerValue) : list Patch :=
 match bs with
 | []=>[]
 | (a,z,v)::more=>(a,z-a,v)::ranges more
 end.
Lemma whole s : firstn (length (s:Text)) s=s.
Proof. induction s;cbn;congruence. Qed.

(* A mismatch is resolved from the live owner, independent of the value
   that failed re-import. No optional export participates in the decision. *)
