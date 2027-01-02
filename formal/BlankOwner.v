(* The implicit end paragraph has a source insertion site even when
   it contributes no unit to the run tree. No proposal chooses the
   position or grants a right to consume surrounding text. *)
From Corelib Require Import Lists.ListDef.
Require Import Kernel EditRender Native NativeEdit Operations StringEditor
  Selection Restriction Balance Rank Damage KeptRuns CommandProgram Commands MarkupProgram.
Set Implicit Arguments.

Theorem point_exact eligible basis old current removed :
  emptyOwner eligible basis old current removed=true <->
    eligible=true /\ basis=old /\ basis=current /\ removed=0.
Proof.
  unfold emptyOwner. split.
  - intro H. apply andb_iff in H as [H R]. apply andb_iff in H as [H Y].
    apply andb_iff in H as [E X]. apply eqb_true in X,Y,R. auto.
  - intros [-> [<- [<- ->]]]. now rewrite self_equal.
Qed.
Theorem insert_exact limit left right value :
  let old:=left++right in let added:=left++value++right in
  length old<=limit -> length added<=limit -> seam old (length left)=true ->
  insertAt limit old (length left) value=Some added.
Proof.
  intros old added L R H.
  pose proof (@full_intent limit left [] right value) as X.
  cbn [length app] in X. rewrite <-plus_n_O in X. exact (X L R H H).
Qed.

(* The increase in the visible character count can be exactly zero.
   Even then a nonempty insertion is a real change with an exact inverse. *)
Theorem zero_visual_delta limit (left hidden tag body:Text) :
  let point:=length left in
  let old:=left++hidden in let next:=left++tag++hidden in
  length old<=limit -> length next<=limit -> seam old point=true ->
  emptyOwner true (length body) (length body) (length body) 0=true /\
  insertAt limit old point tag=Some next /\
  splice next point (length tag) []=old.
Proof.
  intros point old next L R S.
  split;[apply point_exact;auto|].
  split;[now apply insert_exact|]. unfold next,point. rewrite write_exact. reflexivity.
Qed.

Require Import Rendering Schedule DirectUpdate Functions.
(* A structural insertion is a raw command, not a zero-length repaint.
   Count the payload in source coordinates even when it has no glyph.
   The observation can be in the old footprint or the new one. *)
