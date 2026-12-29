(* Higher-order calls. An argument is not an editing instruction. A caller
   may read the state, branch, invoke multiple primitives, and consult their
   results before choosing another operation. A callback may intervene at
   any such boundary. The syntax is well founded, not bounded by a test. *)
From Corelib Require Import Lists.ListDef.
Require Import Kernel EditRender Operations Rendering Schedule StringEditor NativeEdit
               Damage DirectUpdate.
Set Implicit Arguments.

Inductive program : Type :=
| Return
| Observe (next:Config -> Document -> program)
| Submit (op:Input) (rest:program)
| Callback (ticket:nat) (area:Region) (rest:program).

(* The reference interpreter contains no cache, callback or paint state. *)
Fixpoint meaning limit c d f : Config*Document :=
  match f with
  | Return => (c,d)
  | Observe k => meaning limit c d (k c d)
  | Submit i rest => meaning limit (environment i) (send limit d (action i)) rest
  | Callback _ _ rest => meaning limit c d rest
  end.

(* ghostDirty is the outstanding coverage obligation for a single arbitrary
   position. Derive it from issued damage and actual accepted deliveries.
   Never assume that an update request is already on screen. ghostWritten
   records the union of writes since the beginning of the observation. *)
Record Buffer := buffer {
  conditions : Config; live : Machine; version : nat;
  pixel : Pixel; ghostDirty : bool; ghostWritten : bool
}.
Definition reads s := (conditions s,logic (live s)).
Definition target broken s p :=
  reference (F broken (conditions s) (logic (live s))) p.
Definition accurate broken p s :=
  invariant broken (conditions s) (live s) /\
  (ghostDirty s=false -> pixel s=target broken s p).
Definition enqueue broken limit p s i :=
  let next:=process broken (conditions s) limit (live s) i in
  let region:=request (narrow i) (fixedWidth i) (projection (live s)) (projection next) in
  buffer (environment i) next (S (version s)) (pixel s)
         (orb (ghostDirty s) (written region (additional i) p)) (ghostWritten s).
Definition receive p s issued area :=
  if admit (Nat.eqb (version s) issued) true (coversPixel area p)
  then buffer (conditions s) (live s) (version s)
              (overdraw (projection (live s)) p []) false true
  else s.
Fixpoint runCall broken limit p s f :=
  match f with
  | Return => s
  | Observe k => runCall broken limit p s (k (conditions s) (logic (live s)))
  | Submit i rest => runCall broken limit p (enqueue broken limit p s i) rest
  | Callback v r rest => runCall broken limit p (receive p s v r) rest
  end.

Lemma projected_correct broken c m :
  invariant broken c m -> projection m = F broken c (logic m).
Proof. intros [_ H]. unfold projection. now rewrite H. Qed.
Theorem preserves_enqueue broken limit p s i :
  accurate broken p s ->
  accurate broken p (enqueue broken limit p s i).
Proof.
  intros [I B]. unfold accurate,enqueue,target in *. cbn [conditions live ghostDirty pixel].
  destruct (move_preserves limit i I) as [_ J]. split; [exact J|].
  rewrite (projected_correct I), (projected_correct J).
  destruct (ghostDirty s); [discriminate|]. rewrite (B eq_refl). cbn [orb].
  unfold written,request. destruct (localDamage _ _ _); [|discriminate].
  destruct (coversPixel (changes _ _) p) eqn:W; [discriminate|].
  intro. exact (row_coverage _ _ _ W).
Qed.
Theorem callback_safe broken p s issued area :
  accurate broken p s -> accurate broken p (receive p s issued area).
Proof.
  intros [I B]. unfold receive. destruct (admit _ _ _);[|now split].
  split;[exact I|]. intro. cbn [pixel]. rewrite paint_order, (projected_correct I).
  reflexivity.
Qed.
Theorem obsolete p s issued area :
  issued <> version s -> receive p s issued area=s.
Proof.
  intro D. unfold receive. destruct (admit _ _ _) eqn:A;[|reflexivity].
  apply fresh_ticket in A. destruct A as [T _]. apply eqb_true in T. now subst.
Qed.
Theorem progress p s : ghostDirty (receive p s (version s) Entire)=false.
Proof. unfold receive. now rewrite self_equal. Qed.

(* A single callback is allowed to be stale, absent or too small. There
   is no delivery assumption in this induction. A second input can arrive
   before ANY part of the first request was painted. *)
Theorem call_law broken limit p f : forall s,
  accurate broken p s ->
  let next:=runCall broken limit p s f in
  reads next=meaning limit (conditions s) (logic (live s)) f /\
  accurate broken p next /\
  (ghostWritten next=false -> ghostWritten s=false /\ pixel next=pixel s).
Proof.
  induction f as [|k IH|i rest IH|v area rest IH]; intros s I.
  - cbn [runCall meaning]. split; [reflexivity|]. auto.
  - exact (IH (conditions s) (logic (live s)) s I).
  - cbn [runCall meaning]. specialize (IH _ (preserves_enqueue limit i I)).
    cbn [enqueue conditions live ghostWritten pixel] in IH.
    rewrite (proj1 (move_preserves limit i (proj1 I))) in IH. exact IH.
  - cbn [runCall meaning]. specialize (IH _ (callback_safe v area I)).
    unfold receive in *. destruct (admit _ _ _); [|exact IH].
    cbn [conditions live ghostWritten pixel] in IH. destruct IH as [A [B C]].
    split;[exact A|]. split;[exact B|]. intro H. now destruct (C H).
Qed.

(* Instantiation at any typed entry e and raw argument a. The preceding
   induction also applies to executions stopped at any publication.
   Outstanding damage is carried even across skipped frames. *)
Definition referenceAt broken p (cd:Config*Document) :=
  reference (F broken (fst cd) (snd cd)) p.
Theorem arbitrary_function {Args:Type} (e:Args -> program) (a:Args)
    broken limit p s :
  accurate broken p s -> ghostDirty s=false -> ghostWritten s=false ->
  let next:=runCall broken limit p s (e a) in
  let X':=meaning limit (conditions s) (logic (live s)) (e a) in
  reads next=X' /\ accurate broken p next /\
  (ghostDirty next=false ->
     pixel next=referenceAt broken p X' /\
     (pixel s<>referenceAt broken p X' -> ghostWritten next=true)).
Proof.
  intros I ready initialWrites. cbn zeta. destruct (call_law limit (e a) I) as [A [B C]].
  split;[exact A|]. split;[exact B|]. intro done. rewrite <-A.
  pose proof (proj2 B done) as D. split; [exact D|].
  intro different. destruct (ghostWritten (runCall broken limit p s (e a))) eqn:W; [reflexivity|].
  destruct (C eq_refl) as [_ Z]. rewrite Z in D. exact (False_rect _ (different D)).
Qed.
Print Assumptions obsolete.
Print Assumptions progress.
Print Assumptions arbitrary_function.

(* Observe an entire public call starting at a published screen. Its
   pending paint events need not be adjacent, or in submission order. *)
Definition startAt broken c d p stamp :=
  buffer c (initial broken c d) stamp (reference (F broken c d) p) false false.
Theorem start_ready broken c d p stamp :
  accurate broken p (startAt broken c d p stamp).
Proof. split;[apply initialized|reflexivity]. Qed.

(* The last delivery need only include a point if it is still dirty.
   It can be a different partial event for each point. No requirement
   to send an extra, whole-window paint or to drain obsolete requests. *)
Definition finish p s area := receive p s (version s) area.
Lemma paid p s area :
  (ghostDirty s=true -> coversPixel area p=true) -> ghostDirty (finish p s area)=false.
Proof.
  unfold finish,receive. rewrite self_equal. unfold admit. cbn [andb].
  destruct (ghostDirty s) eqn:D; intro H.
  - rewrite (H eq_refl). reflexivity.
  - destruct (coversPixel area p);[reflexivity|exact D].
Qed.
Theorem every_result {Args:Type} (e:Args -> program) (a:Args)
    broken limit c d p stamp area :
  let s:=startAt broken c d p stamp in
  let next:=runCall broken limit p s (e a) in
  let result:=meaning limit c d (e a) in
  (ghostDirty next=true -> coversPixel area p=true) ->
  pixel (finish p next area)=referenceAt broken p result /\
  (reference (F broken c d) p<>referenceAt broken p result ->
    ghostWritten (finish p next area)=true).
Proof.
  cbn zeta. intro L.
  pose proof (call_law limit (e a) (start_ready broken c d p stamp)) as [A [I K]].
  cbn [conditions live initial logic startAt] in A.
  rewrite <-A.
  set (s:=runCall _ _ _ _ _) in *.
  pose proof (proj2 (callback_safe (version s) area I) (paid _ _ _ L)) as B.
  unfold finish,receive in *. rewrite self_equal in *.
  destruct (admit _ _ _) eqn:Y.
  - split;[exact B|reflexivity].
  - split;[exact B|]. intro D. destruct (ghostWritten s) eqn:W;[reflexivity|].
    destruct (K eq_refl) as [_ H]. rewrite H in B. exact (False_rect _ (D B)).
Qed.
Print Assumptions every_result.

(* A physical commit consumes the current selection. The specification
   below is concatenation of strings, not a second call to an interpreter.
   It includes replacement of a reversed selection, an empty insertion,
   arbitrary prior composition and an arbitrary post-edit environment. *)
Definition submitHere v c local width extra :=
  Submit (input (CommitText v) c local width extra) Return.
Definition exactEnd d (l r:Text) v :=
  snapshot (asString (l++units v++r))
    (attention (length l+size v) (length l+size v) (attributes (attentionAt d))).
Definition exactCommit d l r v :=
  document (exactEnd d l r v) (currentEnd d::undoStack d) [] (clip d) None.

Theorem commit_observable limit broken c m p i extra local width c' v l x r rev :
  invariant broken c m ->
  units (source (logic m))=l++x++r ->
  focused (logic m)=choose rev (length l) (length l+length x) ->
  endpoints (source (logic m)) (length l) (length x)=true ->
  Nat.leb (length l+length x+length r) limit=true ->
  Nat.leb (length l+length r+size v) limit=true ->
  let d:=logic m in
  let before:=reference (F broken c d) p in
  let next:=runCall broken limit p (buffer c m i before false false)
                           (submitHere v c' local width extra) in
  let result:=exactCommit d l r v in
  let after:=reference (F broken c' result) p in
  logic (live next)=result /\
  currentEnd (invoke limit (logic (live next)) StepBack)=currentEnd d /\
  invoke limit (invoke limit (logic (live next)) StepBack) StepForward=result /\
  (before<>after -> ghostDirty next=true) /\
  (forall area, (ghostDirty next=true -> coversPixel area p=true) ->
      pixel (finish p next area)=after).
Proof.
  intros I H Foc E O N. cbn zeta.
  set (d:=logic m). set (before:=reference (F broken c d) p).
  set (s:=buffer c m i before false false).
  set (op:=submitHere v c' local width extra).
  assert (SI:accurate broken p s) by (split;[exact I|reflexivity]).
  destruct (call_law limit op SI) as [A [J K]].
  assert (M:meaning limit c d op = (c',exactCommit d l r v)).
  { unfold op,submitHere. cbn [meaning action environment send]. unfold d.
    rewrite Foc,(legal_edit_commits (logic m) l x r v rev limit H E O N). reflexivity. }
  change (reads (runCall broken limit p s op)=meaning limit c d op) in A. rewrite M in A.
  unfold reads in A. pose proof (f_equal (@fst Config Document) A) as C. pose proof (f_equal (@snd Config Document) A) as L. cbn [fst snd] in C. cbn [fst snd] in L.
  set (t:=runCall broken limit p s op) in *.
  split;[exact L|]. rewrite L, !implemented_request. split;[reflexivity|].
  split;[reflexivity|].
  assert (T: target broken t p=reference (F broken c' (exactCommit d l r v)) p).
  { unfold target. now rewrite C,L. }
  rewrite <-T. split.
  - intro D. destruct (ghostDirty t) eqn:G;[reflexivity|].
    pose proof (proj2 J G) as B. exact (False_rect _ (D B)).
  - intros area covered. pose proof (proj2 (callback_safe (version t) area J) (paid _ _ _ covered)) as Z.
    unfold finish,receive in *. destruct (admit _ _ _);exact Z.
Qed.
Print Assumptions commit_observable.
