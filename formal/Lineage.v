(* Delayed annotations have a source occurrence, not a new ordinal.
   The index position is computed from the same changes as the spelling.
   A range crossing even one intervening edit has no old ownership. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Native NativeEdit Operations Rendering StringEditor
  Selection Restriction Rank Balance Bridge IndexedRows Pieces Reload Metadata BoundarySearch.
Set Implicit Arguments.
Fixpoint beginsAt (ds:list Delta) i :=
  match ds,i with
  | [],_=>None
  | Some (_,b,_,_)::_,0=>Some b
  | _::rest,S j=>beginsAt rest j
  | _,_=>None
  end.
Definition passed ds pos i :=
  match beginsAt ds i with Some b=>Nat.leb b pos | None=>false end.
Fixpoint rankAt (ds:list Delta) pos :=
  match ds with
  | Some (_,b,_,_)::rest => if Nat.leb b pos then S (rankAt rest pos) else 0
  | _=>0 end.
Fixpoint pastEnd (ds:list Delta) i x y :=
  match ds,i with
  | Some (a,b,n,k)::rest,S j=>pastEnd rest j (a+n) (b+k)
  | _,_ => (x,y) end.
Definition project ds x y q width limit i :=
  let '(a,b):=pastEnd ds i x y in
  if nearChange q width (beginsAt ds i) then None else originalFrom q width limit a b.
Definition ownership ds q width limit :=
  match partition (passed ds q) (S (length ds)) 0 (length ds) with
  | None=>None
  | Some i=>project ds 0 0 q width limit i
  end.
Lemma later_start p : forall a b pos i, Nat.leb b pos=false ->
  passed (instructions a b p) pos i=false.
Proof.
  induction p as [t|k x v more IH]; intros a b pos i H; [now destruct i|].
  destruct i as [|j].
  - change (Nat.leb (b+length k) pos=false).
    destruct (Nat.leb (b+length k) pos) eqn:E;[|reflexivity].
    now rewrite (leb_chain _ _ _ (le_plus _ _) E) in H.
  - apply IH. destruct (Nat.leb (b+length k+length v) pos) eqn:E; [|reflexivity].
    rewrite <-assoc in E. now rewrite (leb_chain _ _ _ (le_plus _ _) E) in H.
Qed.
Lemma rank_cut p : forall a b pos,
  let ds:=instructions a b p in cutAt (passed ds pos) 0 (length ds) (rankAt ds pos).
Proof.
  induction p as [tail|k x v more IH];intros a b pos.
  - split;[constructor|]. split;[constructor|]. intros i _ F. inversion F.
  - specialize (IH (a+length k+length x) (b+length k+length v) pos).
    destruct IH as [_ [A B]]. cbn [instructions rankAt length]. split;[apply le_0_n|].
    destruct (Nat.leb (b+length k) pos) eqn:C.
    + split;[now apply le_n_S|]. intros [|i] L H.
      * exact C.
      * apply B;[apply le_0_n|now apply le_S_n].
    + split;[apply le_0_n|]. intros [|i] _ H.
      * exact C.
      * change (passed (instructions (a+length k+length x) (b+length k+length v) more) pos i=false).
        apply later_start. destruct (Nat.leb (b+length k+length v) pos) eqn:E; [|reflexivity].
        now rewrite (leb_chain _ _ _ (le_plus _ _) E) in C.
Qed.
Theorem exact_rank p a b pos :
  let ds:=instructions a b p in
  partition (passed ds pos) (S (length ds)) 0 (length ds)=Some (rankAt ds pos).
Proof.
  cbn zeta. apply partition_cut; [apply rank_cut|].
  unfold lt. apply le_n_S. destruct (length _);constructor.
Qed.
Print Assumptions exact_rank.

(* Character coordinates here are relative to the start of a plan.
   They identify intervals by construction, regardless of repeated text. *)
Inductive retained : Plan -> nat -> nat -> nat -> Prop :=
| TailRun t i w : i+w<=length t -> retained (Tail t) i i w
| Stay keep d v p i w : i+w<=length keep -> retained (Change keep d v p) i i w
| Beyond keep d v p i j w : retained p i j w ->
    retained (Change keep d v p) (length keep+length d+i) (length keep+length v+j) w.
Inductive inserted : Plan -> nat -> Prop :=
| Fresh keep d v p j : j<length v -> inserted (Change keep d v p) (length keep+j)
| More keep d v p j : inserted p j -> inserted (Change keep d v p) (length keep+length v+j).

Definition lookupPlan p a b q w limit :=
  let ds:=instructions a b p in project ds a b q w limit (rankAt ds q).
Lemma cross_step p a b q w limit keep d v :
  Nat.leb (b+length keep) q=true ->
  lookupPlan (Change keep d v p) a b q w limit =
  lookupPlan p (a+length keep+length d) (b+length keep+length v) q w limit.
Proof.
  intro H. unfold lookupPlan. cbn [instructions rankAt]. rewrite H. reflexivity.
Qed.
Lemma not_reached a b n m : a<=b -> n<m -> a+n<b+m.
Proof.
  intros L R. unfold lt. rewrite plus_n_Sm. exact (plus_both L R).
Qed.
Lemma straight a b i w limit :
  a+i+w<=limit ->
  originalFrom (b+i) w limit a b=Some (a+i).
Proof.
  intro L. unfold originalFrom. rewrite not_beyond_start,sub_plus,(proj1 (le_bool _ _) L). reflexivity.
Qed.
Theorem retained_origin p i j w : retained p i j w -> w<>0 ->
  forall a b limit, a+i+w<=limit -> lookupPlan p a b (b+j) w limit=Some (a+i).
Proof.
  intros T positive. induction T as [t i w P|keep d v more i w P|keep d v more i j w T IH];
    intros a b limit H.
  - apply straight. assumption.
  - assert (K:i<length keep).
    { destruct w as [|w]; [contradiction|]. rewrite <-plus_n_Sm in P.
      exact (trans (le_n_S _ _ (plus_left _ _)) P). }
    assert (L:Nat.leb (b+length keep) (b+i)=false).
    { apply NativeRank.earlier_bound. apply le_bool. exact (not_reached (le_n b) K). }
    unfold lookupPlan. cbn [instructions rankAt]. rewrite L.
    unfold project. cbn [pastEnd beginsAt nearChange].
    rewrite <-assoc,(less_false _ _ (proj1 (le_bool _ _) (plus_both (le_n b) P))).
    now apply straight.
  - rewrite !assoc in H. rewrite !assoc. rewrite cross_step; [now apply IH|].
    rewrite <-assoc. apply le_plus.
Qed.
Lemma earlier_than_cursor p a b q w limit : q<b -> lookupPlan p a b q w limit=None.
Proof.
  intro Q. assert (X:Nat.ltb q b=true) by (apply le_bool;assumption).
  destruct p as [t|k x v more].
  - unfold lookupPlan, project. cbn [instructions rankAt pastEnd nearChange beginsAt].
    unfold originalFrom. now rewrite X.
  - assert (C:Nat.leb (b+length k) q=false).
    { apply NativeRank.earlier_bound,le_bool. exact (trans Q (plus_left _ _)). }
    unfold lookupPlan. cbn [instructions rankAt]. rewrite C. unfold project.
    cbn [pastEnd]. unfold originalFrom. rewrite X. now destruct (nearChange _ _ _).
Qed.
Theorem no_insertion_owner p j : inserted p j ->
  forall a b w limit, lookupPlan p a b (b+j) w limit=None.
Proof.
  intro I. induction I;intros a b w limit;rewrite !assoc.
  - rewrite cross_step;[|apply le_plus]. apply earlier_than_cursor.
    exact (not_reached (le_n _) H).
  - rewrite cross_step;[apply IHI|]. rewrite <-assoc. apply le_plus.
Qed.
Print Assumptions retained_origin.
Print Assumptions no_insertion_owner.

Require Import Fields Adjacent.
Theorem kept_span p i j w limit : retained p i j w -> w<>0 -> i+w<=limit ->
  ownership (instructions 0 0 p) j w limit=Some i.
Proof.
  intros T W L. unfold ownership. rewrite exact_rank.
  exact (@retained_origin p i j w T W 0 0 limit L).
Qed.
Theorem inserted_span p j w limit : inserted p j ->
  ownership (instructions 0 0 p) j w limit=None.
Proof.
  intro T. unfold ownership. rewrite exact_rank. exact (@no_insertion_owner p j T 0 0 w limit).
Qed.

Definition ownerAt (positions:nat->nat) count original :=
  match original with
  | None=>None
  | Some q=>
    match partition (fun j=>Nat.ltb (positions j) q) (S count) 0 count with
    | None=>None
    | Some i=>if andb (Nat.ltb i count) (Nat.eqb (positions i) q) then Some i else None end end.
Definition ascending positions count :=
  forall i j, i<j -> j<count -> positions i<positions j.
Lemma nth_owner positions count i :
  ascending positions count -> i<count -> ownerAt positions count (Some (positions i))=Some i.
Proof.
  intros A I. unfold ownerAt.
  assert (K:cutAt (fun j=>Nat.ltb (positions j) (positions i)) 0 count i).
  { split;[apply le_0_n|]. split;[exact (le_S_n _ _ (le_S _ _ I))|].
    intros x _ X. destruct (Nat.ltb x i) eqn:H.
    - apply le_bool. apply A;[now apply le_bool|assumption].
    - apply less_true,le_bool in H. apply less_false,le_bool.
      destruct (Adjacent.before_or_at i x) as [L|L].
      + exact (le_S_n _ _ (le_S _ _ (A _ _ L X))).
      + rewrite (both_way H L). constructor. }
  rewrite (@partition_cut _ (S count) _ _ _ K ltac:(destruct count;constructor)).
  unfold Nat.ltb. rewrite (proj1 (le_bool _ _) I),self_equal. reflexivity.
Qed.
Definition inheritAt (positions:nat->nat) (values:list Text) p j limit :=
  copy values (ownerAt positions (length values) (ownership (instructions 0 0 p) j 1 limit)).
Theorem surviving_spelling pos earlier v remaining p j limit :
  let old:=earlier++v::remaining in
  let i:=length earlier in
  ascending pos (length old) -> pos i+1<=limit ->
  retained p (pos i) j 1 ->
  inheritAt pos old p j limit=v.
Proof.
  cbn zeta. intros A B T. unfold inheritAt.
  assert (L:length earlier<length (earlier++v::remaining)).
  { rewrite length_app. cbn [length]. unfold lt. rewrite <-plus_n_Sm.
    apply le_n_S,plus_left. }
  rewrite (kept_span T ltac:(discriminate) B), (nth_owner A L). apply kept_token.
Qed.
Theorem inserted_default positions old p j limit :
  inserted p j -> inheritAt positions old p j limit=absent.
Proof. intro I. unfold inheritAt. rewrite (@inserted_span p j 1 limit I). reflexivity. Qed.
Print Assumptions surviving_spelling.
Print Assumptions inserted_default.
