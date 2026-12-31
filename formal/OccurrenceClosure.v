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
Print Assumptions total_single.

Require Import Native QtSliceProgram QtSlices PlanProgram DeliveryProgram NotificationFrame
    OwnerReplay LiveEdit SourceDisplay RenderModel UnifiedPairing.

Lemma deletion_room size a z limit :
  a<=z -> z<=size -> Nat.leb size limit=true -> spliceable size a (z-a) 0 limit=true.
Proof.
  intros A Z H. pose proof (trans A Z) as P. apply le_bool in P,Z,A.
  assert (L:Nat.leb (z-a) (size-a)=true) by now apply sub_le.
  assert (R:forall x n,Nat.leb (x-n) x=true).
  { intros x n. revert x. induction n;intros [|x];cbn;auto using leb_refl,leb_step. }
  unfold spliceable. rewrite H,P,L,(leb_chain _ _ _ (R z a) Z),(leb_chain _ _ _ (R _ _) H).
  reflexivity.
Qed.

(* No source interval, replacement payload or successful lookup is
   supplied for deletion. A legal pair of UTF-16 seams is still needed.
   This is an inline-source theorem; count and the reference environment
   have to come from the same Qt import to instantiate it on screen. *)
Theorem erase_occurrence paragraph bs (before:Text) old refs count pre t post
    limit p l r tail mo mn cuts cfg nextCfg reverse :
  let ts:=tokens refs (units old) in
  let view:=wholeRead paragraph bs in
  length before=columns count ts -> length before=p+l+1+r+tail ->
  length view=p+l+0+r+tail ->
  Nat.leb (length before) limit=true -> Nat.leb (length view) limit=true ->
  Nat.leb (StringEditor.size old) limit=true ->
  (mo=true -> tail=0) -> (mn=true -> tail=0) ->
  outside before view p (l+1+r) (l+0+r) ->
  retained (equalSlice (selected before) (selected view)) (receipt (p+l) 1 0)
           p (l+1+r) (l+0+r) None=true ->
  ts=pre++t::post -> count t=1 -> columns count pre=p+l ->
  endpoints old (rawSize pre) (length (slice t))=true ->
  exists c,
   let m:=afterWrite old cfg nextCfg limit reverse c EmptyString in
   let disk:=diskOf cuts m in
   toRaw limit p l 1 0 r tail mo mn (StringEditor.size old) (mapped count ts)=Some c /\
   splice before (p+l) 1 []=view /\
   units disk=flat_map slice pre++flat_map slice post /\
   splice (units disk) (rawSize pre) 0 (slice t)=units old /\
   StringEditor.source (store m)=disk /\ StringEditor.source (window m)=disk /\
   shown (pixelsIn m)=reopen nextCfg disk /\ freshlyPaired cfg nextCfg old disk.
Proof.
  intros ts view D O N L M U A B X G E K P seams.
  destruct (@total_single refs (units old) count pre t post E K) as [c [C [F Z]]].
  fold ts in C. rewrite <-D,O,P in C.
  assert (J:toRaw limit p l 1 0 r tail mo mn (StringEditor.size old) (mapped count ts)=Some c).
  { unfold toRaw. rewrite O in L. rewrite N in M.
    assert (One:1<>0) by discriminate.
    rewrite (@qt_to_gap limit p l 1 0 r tail mo mn L M A B (or_introl One)).
    exact C. }
  assert (W:writable limit old (beginAt c) (past c-beginAt c) EmptyString=true).
  { pose proof C as R. apply cut_sound in R as [_ [_ [_ [_ [H [T Q]]]]]].
    destruct Q as [[Y _]|[_ [Y _]]];[discriminate|].
    assert (I:beginAt c<=past c) by (eapply trans;[apply le_S,le_n|exact Y]).
    unfold writable. change (StringEditor.size EmptyString) with 0. unfold StringEditor.size.
    rewrite (@deletion_room _ _ _ _ I (trans H T) U).
    rewrite F,Z,raw_join,raw_cons,sub_plus. unfold rawSize. cbn [flat_map length].
    rewrite zero. exact seams. }
  destruct (@notification_to_reopen paragraph bs before old refs count pre t post limit
    p l 0 r tail mo mn c EmptyString cuts cfg nextCfg reverse O N L M A B X G E K P J W)
    as [_ [Q [I [Undo T]]]].
  exists c. split;[exact J|]. split.
  - unfold boundedRead,badSlice in Q. cbn [negb orb Nat.eqb] in Q. exact Q.
  - split;[exact I|]. rewrite F in Undo. split;[exact Undo|exact T].
Qed.
Print Assumptions erase_occurrence.

(* Necessity of the ordinal bridge. Equal total column counts cannot
   identify the owner of a column. Whenever two adjacent tokens trade
   visibility, both projections admit a complete but DIFFERENT raw cut.
   This is a specification gap, not an assertion about a Qt execution. *)
Theorem equal_totals_different_owner refs raw pre x y post f g :
  let ts:=tokens refs raw in
  ts=pre++x::y::post ->
  columns f pre=columns g pre -> columns f post=columns g post ->
  f x=1 -> f y=0 -> g x=0 -> g y=1 ->
  let pos:=columns f pre in
  columns f ts=columns g ts /\
  exists a b,
    replacement (length raw) (columns f ts) pos 1 (mapped f ts)=Some a /\
    replacement (length raw) (columns g ts) pos 1 (mapped g ts)=Some b /\
    beginAt a<beginAt b /\ past a=beginAt b.
Proof.
  intros ts D L R X Y U V pos. split.
  - rewrite D,!visible_join. cbn [columns]. now rewrite X,Y,U,V,L,R.
  - assert (E:ts=(pre++[x])++y::post) by (rewrite <-app_assoc;exact D).
    destruct (@total_single refs raw f pre x (y::post) D X) as [a [A [F Z]]].
    destruct (@total_single refs raw g (pre++[x]) y post E V) as [b [B [G T]]].
    rewrite visible_join in B. cbn [columns] in B.
    rewrite U,zero,<-L in B.
    exists a,b. split;[exact A|]. split;[exact B|].
    rewrite F,G,Z. split;[|reflexivity].
    assert (N:slice x<>[]).
    { apply (@all_positive (length raw) refs None raw x). change (DelimiterCuts.In x ts).
      rewrite D. clear. induction pre;cbn;auto. }
    rewrite raw_join,raw_cons. destruct (slice x);[contradiction|].
    cbn [length Nat.add]. rewrite succ. apply le_n_S,plus_left.
Qed.
Print Assumptions equal_totals_different_owner.
