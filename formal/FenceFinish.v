(* Only the redundant suffix of each delimiter is mutable at finalization.
   The middle may contain arbitrary info strings, CR/LF, foreign delimiters,
   invalid syntax and identical neighbouring blocks. No seam assumptions. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Native NativeEdit Commands FenceLexer
  FenceWidth Rendering Paste.
Set Implicit Arguments.

Lemma repeated_append n m u :
  copies (n+m) u=copies n u++copies m u.
Proof. induction n;cbn;[reflexivity|now rewrite IHn]. Qed.
Lemma split_marker wave k padding :
  delimiter wave (k+padding)=delimiter wave k++copies padding (symbol wave).
Proof. unfold delimiter. exact (repeated_append (3+k) padding (symbol wave)). Qed.
Lemma marker_end prefix wave k :
  endsWith neutral (prefix++delimiter wave k).
Proof.
  unfold delimiter. replace (3+k) with ((2+k)+1).
  - rewrite repeated_append, app_assoc. exists (prefix++copies (2+k) (symbol wave)).
    exists (symbol wave). split; [reflexivity|now destruct wave].
  - cbn. now rewrite <-plus_n_Sm,<-plus_n_O.
Qed.
Lemma kept_end prefix wave k n :
  endsWith neutral ((prefix++delimiter wave k)++copies n (symbol wave)).
Proof. rewrite <-app_assoc,<-split_marker. apply marker_end. Qed.

Definition trimPlan wave k a z leading middle trailing :=
  Change (leading++delimiter wave k) (copies a (symbol wave)) []
    (Change (middle++delimiter wave k) (copies z (symbol wave)) [] (Tail trailing)).
Theorem no_outside_write wave k a z leading middle trailing :
  let p:=trimPlan wave k a z leading middle trailing in
  let original:=leading++delimiter wave (k+a)++middle++delimiter wave (k+z)++trailing in
  before p=original /\
  submitAll original 0 p (Some (0,[])) =
    Some (leading++delimiter wave k++middle++delimiter wave k++trailing).
Proof.
  intros p input.
  assert (B:before p=input).
  { unfold p,input,trimPlan. cbn [before]. now rewrite !split_marker, !app_assoc. }
  split;[exact B|]. rewrite <-B.
  assert (L:legal (before p) 0 p).
  { unfold p,trimPlan. cbn [legal before Nat.add]. repeat split.
    - apply seam_after,marker_end.
    - rewrite <-length_app,app_assoc. apply seam_after,kept_end.
    - rewrite (app_assoc (leading++delimiter wave k)), (app_assoc _ (middle++delimiter wave k)), <- !length_app. apply seam_after. rewrite app_assoc. apply marker_end.
    - rewrite <- !length_app, !app_assoc. apply seam_after,kept_end. }
  rewrite native_all_edits by exact L. unfold p,trimPlan. cbn [after app]. now rewrite !app_assoc.
Qed.

Theorem finished_body wave rows a z leading middle trailing :
  let k:=widthFor wave 0 rows in
  let opening:=delimiter wave (k+a) in
  let closing:=delimiter wave (k+z) in
  let p:=trimPlan wave k a z leading middle trailing in
  let original:=leading++opening++middle++closing++trailing in
  enclose wave 3 rows=3+k /\
  ahead boundary (mark wave k true) rows=false /\
  (forall n, Nat.ltb n k=true -> ahead boundary (mark wave n true) rows=true) /\
  submitAll original 0 p (Some (0,[]))=
  Some (leading++delimiter wave k++middle++delimiter wave k++trailing).
Proof.
  intros k opener closer p original.
  pose proof (@finish_minimal wave rows k k (arbitrary_code_paste wave 0 rows) (leb_refl k)) as E.
  destruct E as [F [_ [_ [A M]]]]. repeat split;try assumption.
  exact (proj2 (no_outside_write wave k a z leading middle trailing)).
Qed.
Print Assumptions finished_body.
