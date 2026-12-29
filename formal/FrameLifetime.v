(* A candidate frame is private during measurement. It owns no display
   position until the second observation has returned. Queries and both
   painting passes may synchronously re-enter any editing action. *)
From Corelib Require Import Lists.ListDef.
Require Import Kernel FrameProgram EditRender NativeEdit DirectUpdate Damage
               Functions PixelCache.
Set Implicit Arguments.

Record Probe := probe {
  pendingBefore : bool; alive : bool; attached : bool; pendingAfter : bool;
  resident : bool; measurements : bool
}.
Definition usable v := ready (pendingBefore v) (alive v) (attached v)
                             (pendingAfter v) (resident v) (measurements v).
Definition eligible v :=
  pendingBefore v=true /\ alive v=true /\ attached v=true /\
  pendingAfter v=true /\ resident v=false /\ measurements v=true.
Theorem ready_exact v : usable v=true <-> eligible v.
Proof.
  unfold eligible. destruct v as [a b c d e f]. destruct a,b,c,d,e,f; cbn [usable eligible ready
    Kernel.deliver pendingBefore alive attached pendingAfter resident measurements negb andb];
    intuition discriminate.
Qed.
(* The no-key fast path has no external visibility callbacks. *)
Definition admitFrame before after keys (checkedToEnd stillOurs:bool) :=
  if usable before then
    match (keys:list nat) with
    | [] => usable after
    | _::_ => if checkedToEnd then canPrune (usable after) stillOurs else false
    end
  else false.
Theorem publication_exact first last keys walked own :
  admitFrame first last keys walked own=true <->
    eligible first /\ eligible last /\ (keys=[] \/ (walked=true /\ own=true)).
Proof.
  unfold admitFrame. destruct (usable first) eqn:F, (usable last) eqn:L.
  - apply ready_exact in F,L. destruct keys,walked,own; cbn; intuition discriminate.
  - split; [destruct keys,walked,own;discriminate|].
    intros [_ [H _]]. apply ready_exact in H. congruence.
  - split;[discriminate|]. intros [H _]. apply ready_exact in H. congruence.
  - split;[discriminate|]. intros [H _]. apply ready_exact in H. congruence.
Qed.
Theorem current_removals {Image} first last keys walked own visible
    (cache:@Cache Image) k :
  admitFrame first last keys walked own=true -> has keys k=true ->
  install visible keys cache (usable last) own k =
    if visible k then cache k else emptyEntry.
Proof.
  intro I. apply publication_exact in I. revert I. intros [_ [H [E|[_ Y]]]] K.
  - now rewrite E in K.
  - apply ready_exact in H. rewrite H,Y. now apply uninterrupted.
Qed.
Print Assumptions publication_exact.
Print Assumptions current_removals.

(* Identity of the immutable allocation is distinct from equal geometry.
   Even a return to identical coordinates does not restore a revoked pin. *)
Record Observation := query {
  entered : option nat; compatible : bool; departed : option nat
}.
Definition stillCurrent owner q :=
  let check observed :=
    match observed with Some n=>(true,Nat.eqb owner n) | None=>(false,false) end in
  let before:=check (entered q) in let after:=check (departed q) in
  currentFrame (fst before) (snd before) (compatible q) (fst after) (snd after).
Definition matches owner q :=
  entered q=Some owner /\ compatible q=true /\ departed q=Some owner.
Theorem checked_identity owner q : stillCurrent owner q=true <-> matches owner q.
Proof.
  unfold matches, stillCurrent. destruct q as [[a|] b [c|]]; cbn [stillCurrent matches currentFrame entered
    departed compatible fst snd negb orb andb]; try (intuition discriminate).
  - destruct (Nat.eqb owner a) eqn:A.
    + apply eqb_true in A. subst a. destruct b; cbn; [|intuition discriminate].
      split.
      * intro H. apply eqb_true in H. now subst.
      * intros [_ [_ H]]. injection H as H. subst. apply self_equal.
    + split; [discriminate|]. intros [H _]. injection H as H. subst.
      now rewrite self_equal in A.
  - destruct (Nat.eqb owner a), b; cbn; intuition discriminate.
Qed.

(* A new allocation can be made for the very same logical revision.
   Observe allocation identity independently from the document stamp. *)
Definition inspected owner before middle last :=
  paint (stillCurrent owner before) (stillCurrent owner middle)
        (stillCurrent owner last) true.
Theorem normal_order owner before middle last :
  inspected owner before middle last=(FrameProgram.Body::Overlay::[]) <->
  matches owner before /\ matches owner middle /\ matches owner last.
Proof.
  unfold inspected.
  assert (H:forall a b c,paint a b c true=(FrameProgram.Body::Overlay::[]) <->
                           a=true /\ b=true /\ c=true).
  { intros a b c. destruct a,b,c; cbn; intuition discriminate. }
  split.
  - intro A. apply H in A. destruct A as [L [M R]].
    apply checked_identity in L,M,R. auto.
  - intros [L [M R]]. apply H. repeat split;now apply checked_identity.
Qed.

(* The interrupted prefix may have left arbitrary ink. Queuing another
   update does not itself fix that ink. Track its whole outstanding debt. *)
Definition retry (s:Buffer) (value:Pixel) (wrote:bool) :=
  buffer (conditions s) (live s) (version s)
         (if wrote then value else pixel s) true (orb wrote (ghostWritten s)).
Record Attempt := attempt {
  owner:nat; entering:Observation; during:Observation;
  leaving:Observation; clip:Region; partialWrites:Region; torn:Pixel
}.
Definition phases e :=
  inspected (owner e) (entering e) (during e) (leaving e).
Definition renderStep p s e :=
  match phases e with
  | (FrameProgram.Body::Overlay::[]) => finish p s (clip e)
  | [Refresh] => retry s (torn e) false
  | _ => retry s (torn e) (andb (coversPixel (clip e) p) (coversPixel (partialWrites e) p))
  end.
Theorem owes_refresh e :
  phases e<>(FrameProgram.Body::Overlay::[]) ->
  phases e=[Refresh] \/ phases e=(FrameProgram.Body::Refresh::[]) \/ phases e=(FrameProgram.Body::Overlay::Refresh::[]).
Proof.
  unfold phases,inspected. destruct (stillCurrent _ _), (stillCurrent _ _),
      (stillCurrent _ _); cbn; intuition.
Qed.
Theorem interrupted_keeps_debt p s e :
  phases e<>(FrameProgram.Body::Overlay::[]) -> ghostDirty (renderStep p s e)=true.
Proof.
  intro H. unfold renderStep. destruct (owes_refresh e H) as [A|[A|A]]; now rewrite A.
Qed.
Theorem interrupted_writes p s e :
  phases e<>(FrameProgram.Body::Overlay::[]) ->
  ghostWritten s=false -> ghostWritten (renderStep p s e)=true ->
  coversPixel (clip e) p=true /\ coversPixel (partialWrites e) p=true.
Proof.
  intros H N. unfold renderStep. destruct (owes_refresh e H) as [A|[A|A]];
    rewrite A; cbn [retry ghostWritten];rewrite N;
    destruct (coversPixel (clip e) p),(coversPixel (partialWrites e) p);intuition discriminate.
Qed.
Print Assumptions interrupted_writes.

Definition stepLaw broken p s t :=
  reads t=reads s /\ accurate broken p t /\
  (ghostWritten t=false -> ghostWritten s=false /\ pixel t=pixel s).
Lemma retry_law broken p s value wrote :
  accurate broken p s -> stepLaw broken p s (retry s value wrote).
Proof.
  intros [H _]. unfold stepLaw, accurate, retry, reads. cbn.
  destruct wrote; cbn; intuition discriminate.
Qed.
Theorem render_step_law broken p s e :
  accurate broken p s -> stepLaw broken p s (renderStep p s e).
Proof.
  intro I. unfold renderStep,phases,inspected.
  destruct (stillCurrent _ _), (stillCurrent _ _), (stillCurrent _ _);
     cbn [paint];try (now apply retry_law).
  pose proof (callback_safe (version s) (clip e) I) as A.
  unfold stepLaw, finish. split;[unfold reads, Functions.receive;now destruct (admit _ _ _)|].
  split;[exact A|]. unfold Functions.receive. destruct (admit _ _ _);[discriminate|auto].
Qed.
Print Assumptions checked_identity.
Print Assumptions normal_order.
Print Assumptions render_step_law.

(* Linearize all calls that completed up to the final guard, including
   edits inside a paint pass. One more outer pass can then finish, fail
   before issuing any draw, or leave a partially drawn surface. *)
Inductive Work := Action (a:program) | Pass (e:Attempt).
Definition advance broken limit p s w :=
  match w with
  | Action f => runCall broken limit p s f
  | Pass e => renderStep p s e
  end.
Fixpoint screenAfter broken limit p s work :=
  match work with
  | []=>s
  | w::rest=>screenAfter broken limit p (advance broken limit p s w) rest
  end.
Fixpoint specAfter limit cd work :=
  match work with
  | []=>cd
  | Action f::rest=>specAfter limit (meaning limit (fst cd) (snd cd) f) rest
  | Pass _::rest=>specAfter limit cd rest
  end.
Theorem arbitrary_passes broken limit p work : forall s,
  accurate broken p s ->
  let t:=screenAfter broken limit p s work in
  reads t=specAfter limit (reads s) work /\ accurate broken p t /\
  (ghostWritten t=false -> ghostWritten s=false /\ pixel t=pixel s).
Proof.
  induction work as [|w rest IH]; intros s I; cbn zeta;[auto|].
  cbn [screenAfter].
  assert (K: reads (advance broken limit p s w)=
              (match w with Action f=>meaning limit (conditions s) (DirectUpdate.logic (live s)) f
                         | Pass _=>reads s end) /\
              accurate broken p (advance broken limit p s w) /\
              (ghostWritten (advance broken limit p s w)=false ->
                ghostWritten s=false /\ pixel (advance broken limit p s w)=pixel s)).
  { destruct w;[apply call_law|apply render_step_law];assumption. }
  destruct K as [A [B C]]. destruct (IH _ B) as [D [E F]]. split.
  - rewrite D,A. now destruct w.
  - split;[assumption|]. intro H. destruct (F H) as [N M]. rewrite M. exact (C N).
Qed.

(* A successful pass in the absence of further invalidations. The area
   may be smaller than the viewport. No redraw required for a point
   whose underlying content and all intermediate draws stayed current. *)
Definition stable id region :=
  let sample:=query (Some id) true (Some id) in
  attempt id sample sample sample region Damage.Empty [].
Lemma stable_result p s id region :
  renderStep p s (stable id region)=finish p s region.
Proof.
  unfold renderStep,phases,stable,inspected,stillCurrent.
  cbn [owner entering during leaving entered departed compatible fst snd].
  now rewrite self_equal.
Qed.
Theorem converges broken limit p s work id region :
  accurate broken p s ->
  let t:=screenAfter broken limit p s work in
  let result:=specAfter limit (reads s) work in
  let after:=renderStep p t (stable id region) in
  (ghostDirty t=true -> coversPixel region p=true) ->
  pixel after=referenceAt broken p result /\
  (pixel s<>referenceAt broken p result -> ghostWritten after=true).
Proof.
  intro I. cbn zeta. intro H.
  destruct (arbitrary_passes limit work I) as [A [B C]].
  set (t:=screenAfter _ _ _ _ _) in *. rewrite <-A.
  destruct (render_step_law (stable id region) B) as [K [J L]].
  assert (G:ghostDirty (renderStep p t (stable id region))=false).
  { rewrite stable_result. apply paid. exact H. }
  pose proof (proj2 J G) as Z.
  change (pixel (renderStep p t (stable id region)) =
          referenceAt broken p (reads (renderStep p t (stable id region)))) in Z.
  rewrite K in Z. split;[assumption|]. intro V.
  destruct (ghostWritten (renderStep p t (stable id region))) eqn:W;[reflexivity|].
  destruct (L eq_refl) as [N M]. destruct (C N) as [_ E]. rewrite M,E in Z. contradiction.
Qed.
Print Assumptions arbitrary_passes.
Print Assumptions converges.
