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

Theorem local_structure limit earlier hidden tag body units :
  let before:Text:=earlier++hidden in
  let after:=earlier++tag++hidden in
  let visible:Text:=body++units in
  length before<=limit -> length after<=limit -> seam before (length earlier)=true ->
  emptyOwner true (length body) (length body) (length body) 0=true /\
  insertAt limit before (length earlier) tag=Some after /\
  firstn (length body) visible=body.
Proof.
  intros before after visible L R S.
  split;[apply point_exact;auto|].
  split;[now apply insert_exact|apply keep_prefix].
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
Print Assumptions point_exact.
Print Assumptions local_structure.
Print Assumptions zero_visual_delta.

Require Import Rendering Schedule DirectUpdate Functions.
(* A structural insertion is a raw command, not a zero-length repaint.
   Count the payload in source coordinates even when it has no glyph.
   The observation can be in the old footprint or the new one. *)
Theorem structural_frame limit broken cfg m l r payload pixel local width extra :
  invariant broken cfg m ->
  units (source (logic m))=l++r ->
  seam (l++r) (length l)=true ->
  length (l++r)<=limit ->
  length (l++units payload++r)<=limit ->
  let s:=l++units payload++r in
  let point:=length l in
  let d:=replace (logic m) (asString s) (point+size payload) in
  let e:=Write (choose false point point) payload in
  let prior:=F broken cfg (logic m) in
  let expected:=F broken cfg d in
  insertAt limit (units (source (logic m))) point (units payload)=Some s /\
  logic (advance broken cfg limit m e)=d /\
  applyOne prior (R broken cfg limit m e local width extra) pixel
           (reference prior pixel)=reference expected pixel /\
  (reference prior pixel<>reference expected pixel ->
   Damage.written (Damage.request local width prior expected) extra pixel=true).
Proof.
  intros I X B A C s point d e prior expected.
  split;[rewrite X;now apply insert_exact|].
  assert (H:send limit (logic m) e=d).
  { unfold e,d,point,s. cbn [send].
    pose proof (@every_insert (logic m) l r payload false limit X) as E.
    rewrite <-plus_n_O in E. apply E.
    - unfold endpoints. now rewrite <-plus_n_O,X,B.
    - apply le_bool. now rewrite length_app in A.
    - apply le_bool. unfold size. rewrite !length_app in C.
      now rewrite <-assoc,(comm (length r)).
  }
  destruct (@direct_edit broken cfg limit m e pixel local width extra I) as [L [_ R]].
  rewrite H in L,R. split;[exact L|]. split;[exact R|].
  intro diff. unfold Damage.written,Damage.request.
  destruct (localDamage _ _ _);[|reflexivity].
  destruct (coversPixel (changes _ _) pixel) eqn:P;[reflexivity|].
  exfalso. exact (diff (row_coverage _ _ _ P)).
Qed.
Print Assumptions structural_frame.
