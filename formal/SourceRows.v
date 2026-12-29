(* Public source calls update row candidates before resolving a mate. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations Rendering StringEditor NativeEdit
  Rank FenceLookup RankProgram NativeRank Balance DirectUpdate Native
  RankSplice RowIntervals RetainedRows.
Set Implicit Arguments.

(* No accepted-patch premise. Derive each slice from the same arbitrary
   signed endpoints that reach the source builder. The editable length
   excludes the virtual separator. The row limit includes it. *)
Definition cutIndex predicate limit d tree sel payload :=
  let src:=units (source d) in
  match bounds (source d) sel with
  | None => Some tree
  | Some (pos,n) =>
    if writable limit (source d) pos n payload then
      retainedIndex predicate (S limit) tree (firstn pos src) (selected src pos n)
                    (units payload) (skipn (pos+n) src)
    else Some tree
  end.

Lemma decompose_at (s:Text) a n :
  s=firstn a s++selected s a n++skipn (a+n) s.
Proof.
  unfold selected.
  assert (Z:forall (s:Text) a,skipn (a+n) s=skipn n (skipn a s)).
  { intros t. induction t as [|x xs IH];intros [|k];[reflexivity|destruct n;reflexivity|reflexivity|].
    exact (IH k). }
  now rewrite Z,!take_drop.
Qed.
Lemma asString_app (p q:Text) :
  units (asString (p++q))=units (asString p)++units (asString q).
Proof.
  induction p as [|a p IH];[reflexivity|].
  change (unit (decodeUnit a)::units (asString (p++q))=unit (decodeUnit a)::units (asString p)++units (asString q)).
  now rewrite IH.
Qed.
Lemma valid_splice s a n v :
  units (spliceString s a n v)=firstn a (units s)++units v++skipn (a+n) (units s).
Proof.
  assert (L:forall s k, units (asString (firstn k (units s)))=firstn k (units s)).
  { intro t. induction t as [|ch rest IH];intros [|k];try reflexivity.
    change (unit (decodeUnit (unit ch))::units (asString (firstn k (units rest)))=
            unit ch::firstn k (units rest)). now rewrite roundtrip_unit,IH. }
  assert (R:forall s k, units (asString (skipn k (units s)))=skipn k (units s)).
  { intro t. induction t as [|ch rest IH];intros [|k];try reflexivity.
    - cbn [skipn]. now rewrite exact_string.
    - exact (IH k). }
  unfold spliceString,splice. now rewrite !asString_app,L,R,exact_string.
Qed.
Lemma size_at x n (s v:Text) limit :
  spliceable (length s) x n (length v) limit=true ->
  length (firstn x s++v++skipn (x+n) s)<=limit.
Proof.
  intro H. apply capacity in H. destruct H as [_ [P [N M]]].
  assert (X:x+n<=length s).
  { apply le_bool,Selection.add_within;now apply le_bool. }
  assert (D:forall x (s:Text),x<=length s ->
        length (firstn x s)=x /\ s=firstn x s++skipn x s).
  { intro i0. induction i0;intros [|i rest] U; try solve [inversion U | now split].
    destruct (IHi0 rest (le_S_n _ _ U)) as [A B]. split;cbn [firstn skipn app length];now rewrite ?A,<-?B. }
  destruct (D x s P) as [A _]. destruct (D _ s X) as [B C].
  pose proof (f_equal (@length nat) C) as K. rewrite length_app,B in K.
  rewrite !length_app,A. rewrite K,<-assoc,cancel_middle in M.
  now rewrite (comm (length v) _),assoc.
Qed.

Theorem any_source_call predicate limit d t sel v :
  indexes predicate (units (source d)) t -> size (source d)<=limit ->
  exists next, cutIndex predicate limit d t sel v=Some next /\
    indexes predicate (units (source (issue limit d sel v))) next.
Proof.
  intros T M. rewrite issue_refines.
  unfold cutIndex,change.
  destruct (bounds (source d) sel) as [[a n]|]; [|exists t;now split].
  destruct (writable _ _ _ _ _) eqn:W;[|exists t;now split].
  pose proof (decompose_at (units (source d)) a n) as E.
  set (s:=units (source d)) in *. set (l:=firstn a s).
  set (r:=skipn (a+n) s). set (x:=selected s a n).
  change (s=l++x++r) in E.
  assert (O:indexes predicate (l++x++r) t) by (now rewrite <-E).
  assert (A:S (length (l++x++r))<=S limit) by (rewrite <-E; now apply le_n_S).
  unfold writable in W. apply Damage.andb_iff in W. destruct W as [K _].
  pose proof (@size_at a n s (units v) limit K) as Z.
  destruct (@retained_update predicate (S limit) t l x (units v) r O A (le_n_S _ _ Z))
    as [u [P T1]].
  fold l x r. rewrite P. exists u. split; [reflexivity|].
  change (indexes predicate (units (spliceString (source d) a n v)) u).
  rewrite valid_splice. exact T1.
Qed.
Theorem lookup_after_call predicate limit d t sel v low :
  indexes predicate (units (source d)) t -> size (source d)<=limit ->
  let updated:=source (issue limit d sel v) in
  exists next h, cutIndex predicate limit d t sel v=Some next /\
    flags next=map predicate (physical (units updated)) /\
    floorBound h<=S (S (size updated)) /\
    visits next 0 low<=four h /\ nativeSearch next 0 low=linear next 0 low.
Proof.
  intros T M. cbn zeta. destruct (@any_source_call predicate limit d t sel v T M)
    as [u [P V]]. exists u,(levels u). split;[exact P|]. split;[exact (proj2 V)|].
  split.
  - pose proof (height_bound (full_height u (proj1 V))) as H.
    rewrite external_size,(ranks_agree V) in H.
    exact (trans H (le_n_S _ _ (physical_length _))).
  - split;[|apply ordered_lookup].
    eapply trans;[exact (total_cost u 0 low (Some low) eq_refl)|].
    pose proof (search_cost (number u 0) (Some low)) as G.
    rewrite (proj1 (sizes _ _)) in G. exact G.
Qed.
Print Assumptions any_source_call.
Print Assumptions lookup_after_call.

Fixpoint locateFlags (xs:list bool) base low :=
  match xs with
  | [] => None
  | b::rest =>
    if andb b (Nat.leb low base) then Some base else locateFlags rest (S base) low
  end.
Lemma locate_app l r : forall base low,
  locateFlags (l++r) base low =
    match locateFlags l base low with
    | Some i => Some i | None => locateFlags r (base+length l) low end.
Proof.
  induction l as [|x l IH];intros base low.
  - now rewrite <-plus_n_O.
  - cbn [locateFlags app length]. rewrite IH,<-plus_n_Sm.
    now destruct (andb x _).
Qed.
Lemma linear_flags t : forall base low,
  linear t base low=locateFlags (flags t) base low.
Proof.
  induction t as [|l L i b r R];intros base low;[reflexivity|].
  change (linear (Node l i b r) base low =
          locateFlags (map snd (order l ++ (i,b)::order r)) base low).
  rewrite map_join,locate_app. fold (flags l). rewrite flag_count.
  cbn [linear map snd locateFlags]. rewrite L,R. fold (flags r).
  now destruct (locateFlags _ _ _),b.
Qed.
Definition hitAtOrAfter (m:Marker) (xs:list Text) base low :=
  locateFlags (map (closesLine boundary m) xs) base low.
Lemma no_earlier m xs : forall base low result,
  hitAtOrAfter m xs base low=Some result ->
  exists earlier x later, xs=earlier++x::later /\
    result=base+length earlier /\ Nat.leb low result=true /\
    closesLine boundary m x=true /\
    hitAtOrAfter m earlier base low=None.
Proof.
  unfold hitAtOrAfter.
  induction xs as [|x xs IH]; intros base low result;[discriminate|].
  cbn [map locateFlags].
  destruct (andb _ _) eqn:H.
  - intro E. injection E as E. apply Damage.andb_iff in H. destruct H as [C L].
    subst result. exists [],x,xs. cbn [length app]. rewrite <-plus_n_O. auto.
  - intro P. destruct (IH _ _ _ P) as [pre [y [post [A [B [L [C M]]]]]]].
    exists (x::pre),y,post. cbn [app map locateFlags length]. rewrite H,<-plus_n_Sm.
    rewrite A. auto.
Qed.
Lemma skip_scope m p s base :
  hitAtOrAfter m (p++s) base (base+length p) =
    hitAtOrAfter m s (base+length p) (base+length p).
Proof.
  unfold hitAtOrAfter. revert base. induction p;intro base.
  - now rewrite <-plus_n_O.
  - cbn [length app map locateFlags]. rewrite <-plus_n_Sm.
    assert (H:Nat.leb (S (base+length p)) base=false)
      by exact (not_beyond_start base (length p)).
    rewrite H. destruct (closesLine boundary m a);apply IHp.
Qed.
Lemma ahead_found m xs : forall i low, low<=i ->
  match hitAtOrAfter m xs i low with
  | None => ahead boundary m xs=false
  | Some _ => ahead boundary m xs=true
  end.
Proof.
  unfold hitAtOrAfter. induction xs as [|x xs IH];intros i low L; [reflexivity|].
  cbn [map locateFlags ahead]. rewrite (proj1 (le_bool _ _) L).
  destruct (closesLine boundary m x); [reflexivity|]. exact (IH _ _ (le_S _ _ L)).
Qed.

Definition earliest (m:Marker) low (tail:list Text) answer :=
  match answer with
  | None=>ahead boundary m tail=false
  | Some rank=>
    exists pre endLine rest, tail=pre++endLine::rest /\ rank=low+length pre /\
      ahead boundary m pre=false /\ closesLine boundary m endLine=true
  end.
Lemma earliest_correct m xs low :
  earliest m low xs (hitAtOrAfter m xs low low).
Proof.
  pose proof (ahead_found m xs (le_n low)) as D.
  destruct (hitAtOrAfter _ _ _ _) as [i|] eqn:H;[|exact D].
  destruct (@no_earlier m xs low low i H) as [p [y [s [A [B [_ [C L]]]]]]].
  pose proof (ahead_found m p (le_n low)) as Q. rewrite L in Q.
  exists p,y,s. auto.
Qed.
Theorem first_closer_after_call m limit d t sel v pre tail :
  indexes (closesLine boundary m) (units (source d)) t ->
  size (source d)<=limit ->
  physical (units (source (issue limit d sel v)))=pre++tail ->
  exists next h, cutIndex (closesLine boundary m) limit d t sel v=Some next /\
    floorBound h<=S (S (size (source (issue limit d sel v)))) /\
    visits next 0 (length pre)<=four h /\
    earliest m (length pre) tail (nativeSearch next 0 (length pre)).
Proof.
  intros I B P.
  destruct (@lookup_after_call _ _ _ _ sel v (length pre) I B)
    as [u [h [A [V [K [W R]]]]]].
  exists u,h. split;[exact A|]. split;[exact K|]. split;[exact W|].
  rewrite R,linear_flags,V,P.
  change (earliest m (length pre) tail (hitAtOrAfter m (pre++tail) 0 (0+length pre))).
  rewrite skip_scope. apply earliest_correct.
Qed.
Print Assumptions first_closer_after_call.
