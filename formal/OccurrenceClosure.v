(* Discharge successful localization for a single visible occurrence.
   Count may erase syntax or project any number of UTF-16 units. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations Rendering NativeEdit StringEditor
  Rank Balance Bridge Restriction Selection KeptRuns SourceMarkup LocationLoop
  DelimiterLocation DelimiterCuts DelimiterTrace OwnerPath ReceiptCut
  QtOwnership NotificationPairing UnifiedPairing UnifiedClosure.
Set Implicit Arguments.
Definition rawSize ts := length (flat_map slice ts).
Lemma raw_join a b : rawSize (a++b)=rawSize a+rawSize b.
Proof. unfold rawSize. now rewrite join_slices,length_app. Qed.
Lemma raw_cons t rest : rawSize (t::rest)=length (slice t)+rawSize rest.
Proof. unfold rawSize. cbn [flat_map]. apply length_app. Qed.
Lemma visible_join f a b :
  columns f (a++b)=columns f a+columns f b.
Proof.
  induction a;[reflexivity|]. cbn [app columns]. now rewrite IHa,assoc.
Qed.
Lemma positive_head t rest :
  DelimiterTrace.positive (t::rest) ->
  0<length (slice t) /\ DelimiterTrace.positive rest.
Proof.
  intro P. split.
  - pose proof (P t (or_introl eq_refl)) as N. destruct (slice t);[contradiction|].
    apply le_n_S,le_0_n.
  - intros x X. exact (P x (or_intror X)).
Qed.

Definition atColumn count base ts pos :=
  match walk count ts base pos with
  | Some a=>Some (lookup a (index (fun _=>true) base ts))
  | None=>None end.
Lemma skip_column count t rest base pos :
  0<length (slice t) -> count t<=pos ->
  atColumn count base (t::rest) pos=
  atColumn count (base+length (slice t)) rest (pos-count t).
Proof.
  intros H N. unfold atColumn. cbn [walk index].
  rewrite (less_false _ _ (proj1 (le_bool _ _) N)).
  assert (U:forall xs start i x,walk count xs start i=Some x->start<=x).
  { induction xs;intros start i x E;[discriminate|]. cbn [walk] in E.
    destruct (Nat.ltb _ _);[injection E as E;subst;constructor|].
    eapply trans;[apply plus_left|]. eapply IHxs;exact E. }
  destruct (walk _ _ _ _) as [x|] eqn:E;[|reflexivity].
  apply U in E. assert (K:base<x).
  { pose proof (plus_both (le_n base) H) as A. rewrite succ,zero in A. exact (trans A E). }
  cbn [lookup object anchor]. unfold Nat.ltb. now rewrite (proj1 (le_bool _ _) K).
Qed.

Lemma within_group count xs : forall base rest i,
  DelimiterTrace.positive (xs++rest) -> i<columns count xs ->
  exists x, atColumn count base (xs++rest) i=Some x /\
            base<=first x /\ first x<=last x /\ last x<base+rawSize xs.
Proof.
  induction xs as [|t xs IH];intros base rest i P B;[inversion B|].
  destruct (positive_head P) as [H R]. cbn [columns] in B.
  destruct (Nat.ltb i (count t)) eqn:E.
  - unfold atColumn. cbn [walk index app]. rewrite E.
    cbn [lookup object anchor]. rewrite never_self,self_equal.
    eexists. split;[reflexivity|]. cbn [first last object]. split;[constructor|].
    pose proof (plus_both (le_n base) H) as A. rewrite succ,zero in A.
    assert (Z:base+length (slice t)<>0) by (intro Q;rewrite Q in A;inversion A).
    split.
    + apply le_S_n. now rewrite past_positive.
    + unfold lt. rewrite past_positive by exact Z. rewrite raw_cons,assoc. apply plus_left.
  - apply less_true in E. cbn [app]. rewrite skip_column by (assumption || now apply le_bool).
    assert (D:i-count t<columns count xs).
    { apply (@SparseReplay.strip_base (count t)). rewrite succ,(split_order _ _ E). exact B. }
    destruct (IH (base+length (slice t)) rest _ R D) as [x [K [U [V L]]]].
    exists x. rewrite raw_cons,assoc. split;[exact K|]. split;[eapply trans;[apply plus_left|exact U]|auto].
Qed.

Lemma skip_prefix count pre : forall rest i base,
  DelimiterTrace.positive (pre++rest) ->
  atColumn count base (pre++rest) (columns count pre+i)=
    atColumn count (base+rawSize pre) rest i.
Proof.
  induction pre as [|t pre IH];intros rest i base P.
  - unfold rawSize. cbn [flat_map length]. now rewrite zero.
  - destruct (positive_head P) as [H R]. cbn [app columns].
    rewrite <-assoc,skip_column by auto using plus_left.
    rewrite sub_plus,IH,raw_cons,assoc by assumption. reflexivity.
Qed.

Lemma earlier_edge count pre rest :
  DelimiterTrace.positive (pre++rest) ->
  exists lo, prior (rawSize (pre++rest)) (columns count pre) (mapped count (pre++rest))=Some lo /\
             lo<=rawSize pre.
Proof.
  intro P. unfold prior. destruct (columns count pre) as [|i] eqn:C.
  - exists 0. split;[reflexivity|apply le_0_n].
  - assert (B:i<columns count pre) by (rewrite C;constructor).
    destruct (@within_group count pre 0 rest i P B) as [x [X [_ [_ L]]]].
    change (mapped count (pre++rest) i=Some x) in X. cbn [Nat.eqb].
    replace (S i-1) with i by now destruct i. rewrite X.
    assert (U:last x<rawSize (pre++rest)) by
      (rewrite raw_join;eapply trans;[exact L|apply plus_left]).
    unfold Nat.ltb. rewrite (proj1 (le_bool _ _) U). exists (S (last x)). auto.
Qed.

Lemma later_edge count pre rest :
  DelimiterTrace.positive (pre++rest) ->
  exists hi, following (rawSize (pre++rest)) (columns count (pre++rest)) (columns count pre)
             (mapped count (pre++rest))=Some hi /\ rawSize pre<=hi /\ hi<=rawSize (pre++rest).
Proof.
  intro P. unfold following.
  destruct (Nat.ltb _ _) eqn:E.
  - assert (B:0<columns count rest).
    { apply le_bool in E. rewrite visible_join in E.
      apply (@SparseReplay.strip_base (columns count pre)). now rewrite succ,zero. }
    assert (R:DelimiterTrace.positive (rest++[])).
    { rewrite ScopeBoundaries.append_nil. intros x X. apply P. clear -X.
      induction pre;[exact X|right;assumption]. }
    destruct (@within_group count rest (rawSize pre) [] 0 R B) as [x [X [L [A U]]]].
    rewrite ScopeBoundaries.append_nil in X.
    pose proof (@skip_prefix count pre rest 0 0 P) as J. rewrite zero in J.
    change (mapped count (pre++rest) (columns count pre)=atColumn count (rawSize pre) rest 0) in J.
    rewrite J,X,raw_join.
    assert (T:first x<rawSize pre+rawSize rest) by (eapply trans;[apply le_n_S;exact A|exact U]).
    unfold Nat.ltb. rewrite (proj1 (le_bool _ _) T). exists (first x).
    split;[reflexivity|]. split;[exact L|]. eapply trans;[apply le_S,le_n|exact T].
  - exists (rawSize (pre++rest)). rewrite raw_join. auto using plus_left,le_n.
Qed.

(* Derive the old source cuts. No supplied map, correct offset or
   successful localization is a hypothesis. Zero-column tokens before
   and after the selected object remain outside the cut. *)
Theorem total_single refs raw count pre t post :
  let ts:=tokens refs raw in
  ts=pre++t::post -> count t=1 ->
  exists c, replacement (length raw) (columns count ts) (columns count pre) 1 (mapped count ts)=Some c /\
    beginAt c=rawSize pre /\ past c=rawSize (pre++[t]).
Proof.
  intros ts E K.
  assert (P:DelimiterTrace.positive ts).
  { intros x X. exact (@all_positive (length raw) refs None raw x X). }
  assert (SZ:rawSize ts=length raw) by (unfold rawSize,ts,tokens;now rewrite lex_exact).
  assert (J:ts=(pre++[t])++post) by (rewrite <-app_assoc;exact E).
  assert (R:columns count (pre++[t])=columns count pre+1).
  { rewrite visible_join. cbn [columns]. now rewrite K. }
  destruct (@object_mapping refs raw count pre t post E K) as [x [X [F [Z _]]]].
  fold ts in X.
  assert (B:0<length (slice t)).
  { assert (I:DelimiterCuts.In t ts).
    { rewrite E. clear. induction pre;cbn;auto. }
    specialize (P t I). destruct (slice t);[contradiction|]. apply le_n_S,le_0_n. }
  assert (V:S (last x)=rawSize (pre++[t])).
  { rewrite raw_join,raw_cons. unfold rawSize. cbn [flat_map length].
    rewrite zero. now rewrite Z,length_app. }
  assert (A:first x=rawSize pre) by exact F.
  assert (G:first x<S (last x)).
  { rewrite F,Z,length_app. pose proof (plus_both (le_n (length (flat_map slice pre))) B) as D.
    now rewrite succ,zero in D. }
  assert (T:permits 0 (columns count ts) (columns count pre) 1=true).
  { apply in_grant;[apply le_0_n|]. rewrite J,visible_join,R. apply plus_left. }
  pose proof (earlier_edge count pre (t::post) (eq_rect _ DelimiterTrace.positive P _ E)) as Q.
  rewrite <-E,SZ in Q. destruct Q as [lo [L Low]].
  pose proof (later_edge count (pre++[t]) post (eq_rect _ DelimiterTrace.positive P _ J)) as Y.
  rewrite <-J,SZ,R in Y. destruct Y as [hi [H [High U]]].
  exists (cut lo (first x) (S (last x)) hi). split;[|auto].
  apply cut_complete;try assumption;try discriminate.
  - now rewrite cancel_end.
  - now rewrite A.
  - now rewrite V.
Qed.

Require Import Native QtSliceProgram QtSlices PlanProgram DeliveryProgram NotificationFrame
    OwnerReplay LiveEdit SourceDisplay RenderModel UnifiedPairing.

(* No source interval, replacement payload or successful lookup is
   supplied for deletion. A legal pair of UTF-16 seams is still needed.
   This is an inline-source theorem; count and the reference environment
   have to come from the same Qt import to instantiate it on screen. *)

(* Necessity of the ordinal bridge. Equal total column counts cannot
   identify the owner of a column. Whenever two adjacent tokens trade
   visibility, both projections admit a complete but DIFFERENT raw cut.
   This is a specification gap, not an assertion about a Qt execution. *)
