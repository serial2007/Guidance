(* Connect actual relative-input receipts, preedit, history and the
   direct-update theorem. All lengths refer to logical UTF-16 positions.
   The observation point can lie in either the old or the new image. *)
From Corelib Require Import Lists.ListDef.
Require Import Kernel EditRender Operations Rendering Schedule StringEditor NativeEdit
  Damage IMEProgram InputMethod DirectUpdate Functions.
Set Implicit Arguments.

Definition validCommit limit d delta n payload draft p :=
  size (source d)<=limit /\
  consent limit (size (source d)) (focused d) delta n (size payload) (size draft) p /\
  safeCuts (source d) (start p) (deleted p) (IMEProgram.target p) (erased p)=true.
Definition outcome d p payload draft :=
  let old:=units (source d) in
  let text:=replaceBoth old p (units payload) in
  let caret:=imeCaret (start p) (IMEProgram.target p) (erased p) (size payload) in
  placeDraft (replace d (asString text) caret) draft.

Theorem invalid limit d delta n v draft :
  (forall p,~ validCommit limit d delta n v draft p) ->
  invoke limit d (InputMethodCommit delta n v draft)=d.
Proof.
  intro N. cbn [invoke]. unfold invokeIME.
  destruct (Nat.leb _ _) eqn:H;[|reflexivity]. apply Balance.le_bool in H.
  destruct (resolve _ _ _ _ _ _ _) as [p|] eqn:E;[|reflexivity].
  destruct (safeCuts _ _ _ _ _) eqn:S;[|reflexivity].
  exfalso. apply (N p). split;[exact H|]. split;[|exact S].
  exact (proj1 (admissible _ _ _ _ _ _ H) E).
Qed.

Theorem committed limit d delta n payload draft p :
  validCommit limit d delta n payload draft p ->
  (payload<>EmptyString \/ erased p<>0) ->
  let next:=invoke limit d (InputMethodCommit delta n payload draft) in
  next=outcome d p payload draft /\
  currentEnd (invoke limit next StepBack)=currentEnd d /\
  invoke limit (invoke limit next StepBack) StepForward=placeDraft next EmptyString.
Proof.
  intros [L [C K]] writes. cbn zeta.
  assert (O:invoke limit d (InputMethodCommit delta n payload draft)=outcome d p payload draft).
  { cbn [invoke]. unfold invokeIME.
    rewrite (proj1 (Balance.le_bool _ _) L), (proj2 (@admissible _ _ _ _ _ _ _ _ L) C), K.
    unfold finishIME,outcome. rewrite projected,caret_rule.
    destruct payload,(erased p);try reflexivity;destruct writes;contradiction. }
  rewrite O. repeat split.
Qed.

Theorem temporary limit d delta draft p :
  validCommit limit d delta (Offset 0) EmptyString draft p ->
  invoke limit d (InputMethodCommit delta (Offset 0) EmptyString draft)=placeDraft d draft.
Proof.
  intros [L [C K]]. unfold invokeIME;cbn [invoke]. unfold invokeIME.
  rewrite (proj1 (Balance.le_bool _ _) L), (proj2 (@admissible _ _ _ _ _ _ _ _ L) C), K.
  destruct C as [_ [H _]]. injection H as E. unfold finishIME. now rewrite <-E.
Qed.
Theorem commit_screen limit broken c m pos local width extra delta removed payload draft p :
  invariant broken c m ->
  validCommit limit (logic m) delta removed payload draft p ->
  (payload<>EmptyString \/ erased p<>0) ->
  let e:=InputMethodCommit delta removed payload draft in
  let result:=outcome (logic m) p payload draft in
  let before:=reference (F broken c (logic m)) pos in
  let after:=reference (F broken c result) pos in
  let update:=R broken c limit m e local width extra in
  applyOne (F broken c (logic m)) update pos before=after /\
  (before<>after -> written (request local width (F broken c (logic m))
                                       (F broken c result)) extra pos=true).
Proof.
  intros I V W e result before after update.
  assert (D:send limit (logic m) e=result).
  { rewrite <-implemented_request. exact (proj1 (@committed limit _ _ _ _ _ p V W)). }
  split.
  - pose proof (@direct_edit broken c limit m e pos local width extra I) as [_ [_ Q]].
    unfold after. now rewrite <-D.
  - intro diff. unfold written,request.
    destruct (localDamage _ _ _);[|reflexivity].
    destruct (coversPixel (changes _ _) pos) eqn:P;[reflexivity|].
    exfalso. exact (diff (row_coverage _ _ _ P)).
Qed.
Print Assumptions invalid.
Print Assumptions temporary.
Print Assumptions committed.
Print Assumptions commit_screen.

(* With a nonempty, possibly reversed selection the plan describes the
   tentative deletion of that selection. An empty commit with zero
   replacement length MUST NOT execute that tentative deletion. *)
Theorem empty_commit_preserves_selection limit d delta draft :
 let next:=invoke limit d (InputMethodCommit delta (Offset 0) EmptyString draft) in
 currentEnd next=currentEnd d /\ undoStack next=undoStack d /\
 redoStack next=redoStack d /\ clip next=clip d.
Proof.
 rewrite implemented_request. cbn [send]. unfold relativeInput.
 destruct (Nat.leb _ _);[|now repeat split].
 destruct (bounds _ _) as [[a n]|];[|now repeat split].
 destruct (relativePosition _ _) as [p|];[|now repeat split].
 destruct (andb _ _);now repeat split.
Qed.
Print Assumptions empty_commit_preserves_selection.
