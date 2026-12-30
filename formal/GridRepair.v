(* Table E rows. gridrepair.py checks restoration and the live frame
   ownership loop, in addition to the normal recovery ingress. Text offsets
   are source or view units respectively. A parser shape and the observed
   Qt frame shape are separate numeric inputs, never identified in advance. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations RecoveryProgram RefHistoryProgram RefHistory.
Set Implicit Arguments.

Theorem grid_scan_exact (prefix css prior old tail live:Text) :
  gridScan (prefix++css++prior++old++tail) (length prefix)
    (length (prefix++css)) (length (prefix++css++prior)) live =
  css++prior++live.
Proof.
  unfold gridScan,gridCandidate.
  assert (Len:length (prefix++css)-length prefix=length css)
    by (rewrite length_app;apply sub_plus).
  rewrite Len,copy_exact.
  rewrite (app_assoc prefix css (prior++old++tail)),(app_assoc prefix css prior).
  rewrite (length_app (prefix++css) prior),sub_plus,copy_exact. reflexivity.
Qed.

Lemma nat_same n : Nat.eqb n n=true.
Proof. induction n;cbn;auto. Qed.

Theorem grid_ready (rows columns:nat) :
  gridReady 1 0 rows rows 1 rows columns columns=true.
Proof. unfold gridReady. now rewrite !nat_same. Qed.

Theorem grid_shape groups first rows feeds frames actualRows columns actualColumns :
  gridReady groups first rows feeds frames actualRows columns actualColumns=true ->
  groups=1 /\ first=0 /\ rows=feeds /\ frames=1 /\ actualRows=rows /\ actualColumns=columns.
Proof.
  unfold gridReady.
  destruct (Nat.eqb groups 1) eqn:A;[|discriminate].
  destruct (Nat.eqb first 0) eqn:B;[|discriminate].
  destruct (Nat.eqb rows feeds) eqn:C;[|discriminate].
  destruct (Nat.eqb frames 1) eqn:D;[|discriminate].
  destruct (Nat.eqb actualRows rows) eqn:E;[|discriminate].
  destruct (Nat.eqb actualColumns columns) eqn:F;[|discriminate].
  intro. repeat split;now apply eqb_true.
Qed.

(* The preceding frame is joined only at a single LF boundary. *)
Theorem grid_scope n :
  gridJoin true true (S (S n)) 124=true /\
  gridJoin true true (S (S n)) LF=false /\
  gridJoin true false n 124=false /\
  gridJoin false true n 124=false.
Proof. repeat split;reflexivity. Qed.

Theorem grid_single_seam :
  gridSeam true true true false false=true /\
  (forall v b n l, gridSeam v false b n l=false) /\
  (forall v x b l, gridSeam v x b true l=false) /\
  (forall v x b n, gridSeam v x b n true=false).
Proof. repeat split;intros;repeat match goal with x:bool |- _=>destruct x end;reflexivity. Qed.

Theorem grid_while_active ready stale :
  gridLeave (event true true true true false false false false true true false)
      true ready stale=Wait /\
  gridLeave (event true true false true true false false false true true false)
      true ready stale=Wait.
Proof. split;reflexivity. Qed.

Theorem grid_on_leave single rows columns :
  gridLeave (event true single false true false false false false true true false)
      true (gridReady 1 0 rows rows 1 rows columns columns)
      (gridStale false false true true false false false)=Install /\
  gridEffects=Parse::Flush::Fold::Replace::Index::Gutter::RecoveryProgram.Layout::Invalidate::Bind::Context::[].
Proof. rewrite grid_ready. destruct single;split;reflexivity. Qed.

(* Saving before focus moves: only verified pending E lines may be kept
   outside of the visible prefix. A mismatch stops the scan. *)
Fixpoint heldLines (raw:list Text) : list (bool*Text) :=
  match raw with []=>[] | x::rest=>(true,x)::heldLines rest end.
Lemma same_text x : gridSame x x=true.
Proof. induction x;[reflexivity|]. cbn. now rewrite nat_same,IHx. Qed.
Lemma same_sound x y : gridSame x y=true -> x=y.
Proof.
  revert y. induction x as [|a x IH]; destruct y as [|b y];cbn;try discriminate;auto.
  destruct (Nat.eqb a b) eqn:eq;[|discriminate]. intro H. now rewrite (eqb_true _ _ eq),(IH y H).
Qed.
Theorem grid_bind_held actual extra suffix :
  gridBound actual extra (heldLines extra++suffix)=actual.
Proof.
  unfold gridBound. assert (H:gridPending extra (heldLines extra++suffix)=true).
  { induction extra;[reflexivity|]. cbn. now rewrite same_text,IHextra. }
  now rewrite H.
Qed.
Theorem grid_bind_only_held extra shown :
  gridPending extra shown=true -> exists rest,shown=heldLines extra++rest.
Proof.
  revert shown. induction extra as [|x xs IH];intros shown.
  - intro. now exists shown.
  - destruct shown as [|[e y] ys];[discriminate|].
    destruct e;[|discriminate]. cbn. destruct (gridSame x y) eqn:S;[|discriminate].
    intro H. destruct (IH ys H) as [rest E]. exists rest. cbn. now rewrite (same_sound _ _ S),E.
Qed.

(* Parser scope can widen to include CSS and preceding rows. Source write
   permission and the visual projection are distinct half-open intervals. *)
Theorem grid_local_edit (prefix css prior l old r tail value:Text) :
  let before:=prefix++css++prior++l++old++r++tail in
  let n:=length (prefix++css++prior++l) in
  let fresh:=splice before n (length old) value in
  let local:=gridScan before (length prefix) (length (prefix++css))
               (length (prefix++css++prior)) (l++value++r) in
  fresh=prefix++css++prior++l++value++r++tail /\
  selected fresh (length prefix) (length local)=local /\
  splice fresh n (length value) old=before.
Proof.
  cbn zeta.
  assert (R:gridScan (prefix++css++prior++l++old++r++tail) (length prefix) (length (prefix++css))
             (length (prefix++css++prior)) (l++value++r)=css++prior++l++value++r).
  { rewrite (app_assoc l old (r++tail)),(app_assoc (l++old) r tail).
    apply grid_scan_exact. }
  rewrite R.
  assert (W:forall a b c d x y z:Text,
    splice (a++b++c++d++x++z) (length (a++b++c++d)) (length x) y =
    a++b++c++d++y++z).
  { intros. rewrite !app_assoc. rewrite <- (app_assoc (((a++b)++c)++d) x z),write_exact.
    now rewrite !app_assoc. }
  rewrite !W. repeat split.
  rewrite (app_assoc value r tail),(app_assoc l (value++r) tail),
          (app_assoc prior (l++value++r) tail),(app_assoc css (prior++l++value++r) tail).
  apply copy_exact.
Qed.

Theorem grid_mirror_exact (before fragment after value:Text) :
  gridMirror (before++fragment++after) (length before) (length (before++fragment)) value =
  before++value++after.
Proof. unfold gridMirror. now rewrite length_app,sub_plus,write_exact. Qed.

Theorem grid_single_command (prefix old live projected tail:Text) :
  let plan:=Change prefix old live projected (End tail) in
  let command:=register 0 0 plan in
  let inverse:=captureInverse 0 0 command (prefix++projected++tail) in
  let restored:=replayParts command (prefix++projected++tail) in
  restored=prefix++old++tail /\
  replayParts inverse restored=prefix++projected++tail /\
  captureInverse 0 0 inverse restored=command.
Proof. exact (one_undo_one_redo (Change prefix old live projected (End tail))). Qed.
Print Assumptions grid_local_edit.
Print Assumptions grid_on_leave.
Print Assumptions grid_bind_held.
Print Assumptions grid_single_command.

Require Import Lineage Rank.
(* Projected whitespace can place the first visible field beyond the
   first delimiter. Even in that case, a neighbour has no write right
   over the table's anchor or the CSS preceding it. *)
Theorem frame_limit_sound estimate attachment :
 frameLimit estimate attachment<=estimate /\ frameLimit estimate attachment<=attachment.
Proof. split;[apply RefHistory.minL|apply RefHistory.minR]. Qed.

Theorem preceding_change_keeps_layout
 (prefix removed input css rest:Text) first pos earlier style later limit estimate :
 let attachment:=length prefix+length removed in
 let anchor:=attachment+length css in
 let moved:=length prefix+length input+length css in
 let edit:=EditRender.Change prefix removed input (Tail (css++first::rest)) in
 attachment<=estimate ->
 ascending pos (length (earlier++style::later)) ->
 pos (length earlier)=anchor -> anchor+1<=limit ->
 frameLimit estimate attachment=attachment /\
 EditRender.after edit=prefix++input++css++first::rest /\
 inheritAt pos (earlier++style::later) edit moved limit=style.
Proof.
 intros attachment anchor moved edit H A I B.
 split.
 - assert (eq:forall i j:nat, i<=j -> j<=i -> i=j).
   { induction i;intros [|j] U V;try reflexivity;try solve [inversion U|inversion V].
     f_equal. apply IHi;now apply le_S_n. }
   apply eq;[apply RefHistory.minR|apply RefHistory.lowerMin;auto].
 - split;[reflexivity|].
   apply surviving_spelling;[assumption|now rewrite I|].
   rewrite I. unfold edit,anchor,attachment,moved.
   apply Beyond,TailRun. rewrite length_app. apply Rank.plus_both;[apply le_n|].
   cbn [length]. apply le_n_S,le_0_n.
Qed.
Print Assumptions preceding_change_keeps_layout.
