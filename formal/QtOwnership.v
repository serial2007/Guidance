(* Derive the old and live coordinates from a Qt notification and retained
   runs. A run contains positions, never the spelling of an occurrence. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations Rendering Native StringEditor
  NativeEdit Notice Restriction Rank Balance Damage Selection Bridge SparseReplay
  QtSliceProgram QtSlices NotificationFrame QtCalls DelimiterLocation OwnerKernel OwnerPath.
Set Implicit Arguments.

Theorem entire_receipt a len pos count :
  receives a len pos count=true <-> a<=pos /\ pos+count<=a+len.
Proof.
  unfold receives. split.
  - intro E. apply andb_iff in E as [E K]. apply andb_iff in E as [P D].
    pose proof (add_within _ _ _ D K) as Q. apply le_bool in Q.
    pose proof (plus_both (le_n a) Q) as T. rewrite assoc,(split_order _ _ P) in T.
    split;[apply le_bool|];assumption.
  - intros [P U]. apply le_bool in P. rewrite P. apply le_bool in U.
    pose proof (split_order _ _ P) as S.
    assert (H:Nat.leb (pos-a+count) len=true).
    { rewrite <-S in U. rewrite <-assoc in U. apply le_bool. apply le_bool in U. now apply strip_base in U. }
    pose proof (leb_chain _ _ _ (le_plus _ _) H) as B.
    rewrite B,(suffix_fits _ _ _ H). reflexivity.
Qed.

Definition oldEnd (r:Run) := original r+width r.
Definition nowEnd (r:Run) := live r+width r.
Definition previousEnd f (p:option Run) := match p with None=>0 | Some r=>f r end.
Inductive Passed (pos:nat) : option Run -> list Run -> option Run -> Prop :=
| Here p : Passed pos p [] p
| Pass p r more final : live r<pos -> nowEnd r<=pos ->
    Passed pos (Some r) more final -> Passed pos p (r::more) final.

(* Exact characterization of the search around a gap. A point strictly
   inside a retained piece cannot yield a replacement permission. *)
Fixpoint positive (rs:list Run) :=
  match rs with []=>True | r::tail=>0<width r /\ positive tail end.
Theorem sides pos rs prior a b :
  positive rs ->
  neighbours pos rs prior=(a,b) ->
  exists prefix rest,
    rs=prefix++rest /\
    ((Passed pos prior prefix a /\
      match b with
      | None=>rest=[]
      | Some r=>exists tail,rest=r::tail /\ pos<=live r /\ pos<nowEnd r end)
    \/ (exists r,a=Some r /\ b=Some r /\ live r<pos /\ pos<nowEnd r)).
Proof.
  revert prior. induction rs as [|r rs IH];intros prior P.
  - cbn [neighbours]. intro E. injection E as E F. subst.
    exists [],[]. split;[reflexivity|left]. split;[constructor|reflexivity].
  - destruct P as [W P]. cbn [neighbours]. destruct (Nat.ltb pos (live r+width r)) eqn:Z.
    + intro E. injection E as E F. subst. exists [],(r::rs). split;[reflexivity|].
      apply le_bool in Z. destruct (Nat.ltb (live r) pos) eqn:L.
      * right. exists r. apply le_bool in L. auto.
      * left. split;[constructor|]. exists rs. split;[reflexivity|].
        apply less_true,le_bool in L. auto.
    + intro H. apply less_true,le_bool in Z.
      destruct (Nat.ltb (live r) pos) eqn:L.
      * destruct (IH _ P H) as [p [t [E Q]]]. exists (r::p),t.
        split;[cbn;congruence|]. destruct Q as [[A B]|Q];[left|now right].
        split;[econstructor;[apply le_bool;exact L|exact Z|exact A]|exact B].
      * apply less_true,le_bool in L. (* Zero-length leaves are not materialized. *)
        exfalso. pose proof (plus_both (le_n (live r)) W) as D.
        rewrite <-plus_n_Sm,<-plus_n_O in D. exact (no_cycle (trans D (trans Z L))).
Qed.

Definition nextStart (f:Run->nat) limit (p:option Run) := match p with None=>limit | Some r=>f r end.
Theorem bound_to_original n m pos count rs g :
  positive rs -> bindReceipt n m rs pos count=Some g ->
  exists pre post a b,
    rs=pre++post /\ Passed pos None pre a /\
    (match b with None=>post=[] | Some r=>exists tail,post=r::tail /\ pos<=live r end) /\
    oldStart g=previousEnd oldEnd a /\ oldStart g+removed g=nextStart original n b /\
    nowStart g=previousEnd nowEnd a /\ nowStart g+added g=nextStart live m b /\
    oldStart g+removed g<=n /\ nowStart g<=pos /\ pos+count<=nowStart g+added g.
Proof.
  intros P. unfold bindReceipt,gapAt.
  destruct (Nat.leb pos m);[|discriminate].
  destruct (neighbours pos rs None) as [a b] eqn:E.
  destruct (OwnerKernel.bounds _ _ _ _ _ _) eqn:B;[|discriminate].
  destruct (receives _ _ _ _) eqn:R;[|discriminate].
  destruct (andb _ _);[discriminate|]. intro H. injection H as H. subst g.
  unfold OwnerKernel.bounds in B. apply andb_iff in B as [B U].
  apply andb_iff in B as [B O]. apply andb_iff in B as [L Z].
  destruct (@sides pos rs None a b P E) as [pre [post [D [[A T]|[r [-> [-> [K _]]]]]]]].
  - exists pre,post,a,b. split;[exact D|]. split;[exact A|]. split.
    + destruct b;[destruct T as [t [-> [G _]]];eauto|assumption].
    + cbn [oldStart removed nowStart added] in *.
      apply entire_receipt in R. rewrite (split_order _ _ O),(split_order _ _ (leb_chain _ _ _ L Z)).
      split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
      split;[now apply le_bool|]. rewrite (split_order _ _ (leb_chain _ _ _ L Z)) in R. exact R.
  - apply le_bool in Z. exfalso. exact (no_cycle (trans K Z)).
Qed.

(* The retained sequence for a splice of a previously intact version.
   Neither old nor inserted text participates in finding the target. *)
Definition retainedSides p n k r :=
  (if Nat.eqb p 0 then [] else [kept 0 0 p])++
  (if Nat.eqb r 0 then [] else [kept (p+k) (p+n) r]).
Lemma around p n k r :
  neighbours p (retainedSides p n k r) None=
    (if Nat.eqb p 0 then None else Some (kept 0 0 p),
     if Nat.eqb r 0 then None else Some (kept (p+k) (p+n) r)).
Proof.
  assert (L:Nat.ltb (p+k) p=false) by apply not_beyond_start.
  destruct p as [|p].
  - destruct r as [|r];[reflexivity|].
    cbn [retainedSides neighbours live width app Nat.eqb].
    rewrite L,DelimiterLocation.succ. reflexivity.
  - assert (U:forall q,Nat.ltb (S p) (S p+k+S q)=true).
    { intro q. rewrite DelimiterLocation.succ. apply le_bool,le_n_S. eapply trans;apply plus_left. }
    destruct r as [|r];cbn [retainedSides neighbours live width app Nat.eqb];
      change (0+S p) with (S p);rewrite never_self;try rewrite L,U;reflexivity.
Qed.

Lemma all_sides p n k r :
  gapAt (p+n+r) (p+k+r) p (retainedSides p n k r)=Some (gap p n p k).
Proof.
  unfold gapAt.
  rewrite (leb_chain _ _ _ (le_plus p k) (le_plus _ r)),around.
  destruct (Nat.eqb p 0) eqn:P, (Nat.eqb r 0) eqn:R;
   try (apply eqb_true in P;subst p);try (apply eqb_true in R;subst r);
   cbn [live original width];rewrite <- ?plus_n_O;
   try change (0+p) with p;
   unfold OwnerKernel.bounds;rewrite ?leb_refl,?le_plus,?sub_plus;
   try reflexivity.
Qed.

Theorem actual_gap p n k r :
  n<>0 \/ k<>0 ->
  bindReceipt (p+n+r) (p+k+r) (retainedSides p n k r) p k=Some (gap p n p k).
Proof.
  intro N. unfold bindReceipt. rewrite all_sides.
  cbn [nowStart oldStart removed added].
  rewrite (proj2 (entire_receipt p k p k) (conj (le_n _) (le_n _))).
  destruct k,n;try reflexivity. intuition congruence.
Qed.

(* A joined notification may cover two unchanged wings. Run editableExtent
   and restrictChange before computing the gap. The position and lengths
   of the object are outputs, not a proposed grant. *)
Definition route limit oldSize newSize lo hi pos take put :=
  match nativeExtent (Some oldSize) (Some newSize) (Some pos) (Some take) (Some put) with
  | Some (n,k)=>match nativeRestrict limit (Some lo) (Some hi) (Some pos) (Some n) (Some k) with
    | Some (a,x,y,_)=>bindReceipt oldSize newSize (retainedSides a x y (oldSize-(a+x))) a y
    | None=>None end
  | None=>None end.

Theorem qt_to_gap limit p l n k r tail leftMarker rightMarker :
  Nat.leb (p+l+n+r+tail) limit=true ->
  Nat.leb (p+l+k+r+tail) limit=true ->
  (leftMarker=true -> tail=0) -> (rightMarker=true -> tail=0) ->
  n<>0 \/ k<>0 ->
  route limit (p+l+n+r+tail) (p+l+k+r+tail) (p+l) (p+l+n) p
        (notified (l+n+r) leftMarker) (notified (l+k+r) rightMarker)=
        Some (gap (p+l) n (p+l) k).
Proof.
  intros O N A B H. unfold route.
  pose proof (native_extent_exact p (l+n+r) (l+k+r) tail leftMarker rightMarker A B) as E.
  rewrite !assoc in E. rewrite E.
  rewrite (native_selection limit p n k l r (leb_chain _ _ _ (le_plus _ _) O)
          (leb_chain _ _ _ (le_plus _ _) N)).
  rewrite <- (assoc (p+l+n) r tail),<- (assoc (p+l+k) r tail),sub_plus.
  now apply actual_gap.
Qed.
Print Assumptions bound_to_original.
Print Assumptions qt_to_gap.
