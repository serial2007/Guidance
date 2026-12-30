(* Regression obligations spanning the most frequently changed boundaries:
   erasing an owner, replaying history, typing and receiving late paints.
   No assumption on the spelling or the order of the intervening callbacks. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations Rendering Schedule StringEditor NativeEdit
  DirectUpdate Damage Functions FrameLifetime ErasureFrame.
Set Implicit Arguments.

Inductive Delivery :=
  | Reply (ticket:nat) (area:Region)
  | PaintPass (pass:Attempt).
Definition interleave (x:Delivery) :=
  match x with
  | Reply id area=>Action (Callback id area Return)
  | PaintPass pass=>Pass pass
  end.
Definition submitAt config local width extra op :=
  Action (Submit (input op config local width extra) Return).
Definition between calls op rest := map interleave calls++op::rest.
Lemma ignore_deliveries limit c d calls rest :
  specAfter limit (c,d) (map interleave calls++rest)=specAfter limit (c,d) rest.
Proof.
  induction calls as [|x xs IH];[reflexivity|]. destruct x;exact IH.
Qed.

(* Every batch may contain duplicate deliveries, failed passes, and
   successful passes covering disjoint regions. Each command is allowed
   to arrive before its predecessor has been repainted. *)
Definition scenario d reverse text cfg local width extra a b c e f :=
  let issue:=submitAt cfg local width extra in
  between a (issue (eraseRequest d reverse))
    (between b (issue StepBack)
      (between c (issue StepForward)
        (between e (issue (CommitText text)) (map interleave f)))).

Theorem logical_result limit initialCfg d reverse text cfg local width extra a b c e f :
  size (source d)<=limit -> size text<=limit ->
  specAfter limit (initialCfg,d) (scenario d reverse text cfg local width extra a b c e f)=
    (cfg,inserted d text).
Proof.
  intros A B. unfold scenario,between,submitAt.
  rewrite ignore_deliveries. cbn [specAfter meaning action environment fst snd].
  rewrite erased_all by assumption.
  rewrite ignore_deliveries. cbn [specAfter meaning action environment fst snd].
  rewrite ignore_deliveries. cbn [specAfter meaning action environment fst snd].
  rewrite ignore_deliveries. cbn [specAfter meaning action environment fst snd].
  change (specAfter limit (cfg,send limit (erased d) (CommitText text)) (map interleave f)=(cfg,inserted d text)).
  rewrite fresh_input by assumption.
  pose proof (ignore_deliveries limit cfg (inserted d text) f []) as E.
  assert (Z:forall xs:list Work,xs++[]=xs) by (induction xs;cbn;congruence).
  now rewrite Z in E.
Qed.

Theorem delayed_redraw broken limit initialCfg d reverse text cfg local width extra
   a b c e f pos stamp canvas :
  size (source d)<=limit -> size text<=limit ->
  let old:=startAt broken initialCfg d pos stamp in
  let events:=scenario d reverse text cfg local width extra a b c e f in
  let pending:=screenAfter broken limit pos old events in
  let final:=renderStep pos pending (stable canvas Entire) in
  reads pending=(cfg,inserted d text) /\
  source (snd (reads pending))=text /\
  currentEnd (invoke limit (invoke limit (snd (reads pending)) StepBack) StepBack)=currentEnd d /\
  pixel final=reference (F broken cfg (inserted d text)) pos /\
  (pixel old<>reference (F broken cfg (inserted d text)) pos -> ghostWritten final=true).
Proof.
  intros A B old events pending final.
  pose proof (start_ready broken initialCfg d pos stamp) as I.
  change (accurate broken pos old) in I.
  pose proof (@logical_result limit initialCfg d reverse text cfg local width extra a b c e f A B) as R.
  change (specAfter limit (reads old) events=(cfg,inserted d text)) in R.
  pose proof (proj1 (@arbitrary_passes broken limit pos events old I)) as O.
  change (reads pending=specAfter limit (reads old) events) in O.
  rewrite R in O. rewrite O. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
  pose proof (@converges broken limit pos old events canvas Entire I (fun _=>eq_refl)) as C.
  rewrite R in C. exact C.
Qed.
Print Assumptions logical_result.
Print Assumptions delayed_redraw.
