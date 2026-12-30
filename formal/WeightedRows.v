(* Prove the joint lengths/eligibility observation of the same C++ tree.
   One row has a payload length and a flag for the marker currently
   being queried. Rotations transport both fields together. *)
From Corelib Require Import Lists.ListDef.
Require Import Kernel EditRender Operations Rendering StringEditor NativeEdit
  Selection Restriction Rank FenceLookup RankProgram NativeRank Balance Bridge
  TreeProgram BuildTree Partitions RankSplice RowIntervals RetainedRows Edges
  AddressProgram Address WeightProgram.
Set Implicit Arguments.

Definition item (predicate:Text->bool) (row:Text) : Item := (length row,predicate row).
Definition holds pred s t :=
  balanced t /\ order t=map (item pred) (physical s).
Lemma coherent pred s t : holds pred s t -> describes s t /\ indexes pred s t.
Proof.
  intros [B O]. unfold describes,widths,rowUnits,indexes,flags. rewrite O.
  generalize (physical s). intro xs. induction xs as [|x xs [L [_ R]]];[auto|].
  cbn [map item fst snd]. rewrite L,R. auto.
Qed.

(* generate() already uses the ordinal of the next item in its input.
   Interpret that ordinal as a read of its two immutable fields. A
   relabelling is proof notation and has no runtime pass. *)
Fixpoint element xs i : Item :=
  match xs,i with [] ,_=>(0,false) | x::_,0=>x | _::rest,S n=>element rest n end.
Fixpoint observe (f:nat->Item) t :=
  match t with
  | Leaf=>Leaf
  | Node l n _ r=>Node (observe f l) (fst (f n)) (snd (f n)) (observe f r)
  end.
Lemma observed f t :
  levels (observe f t)=levels t /\
  (balanced t->balanced (observe f t)) /\
  order (observe f t)=map (fun pair=>f (fst pair)) (order t).
Proof.
  induction t as [|l [L [A E]] n flag r [R [B F]]];[repeat split|].
  cbn [observe levels balanced order]. rewrite L,R,map_join,E,F.
  cbn [map fst]. destruct (f n);cbn [fst snd]. intuition.
Qed.
Lemma read_stream xs : forall i (f:nat->Item) g,
  (forall j,f (i+j)=element xs j) ->
  map (fun pair=>f (fst pair)) (stream g i (length xs))=xs.
Proof.
  induction xs as [|x xs IH];intros i f g H;[reflexivity|].
  cbn [length stream map fst]. pose proof (H 0) as E.
  rewrite <-plus_n_O in E. rewrite E. f_equal. apply IH. intro j.
  cbn [Nat.add]. rewrite plus_n_Sm. apply (H (S j)).
Qed.
Definition build xs :=
  let f:=element xs in
  option_map (observe f) (generate (fun i=>snd (f i)) (length xs) 0 (length xs)).
Theorem built xs : exists t,build xs=Some t /\ balanced t /\ order t=xs.
Proof.
  destruct (@generated (fun i=>snd (element xs i)) (length xs) 0 (length xs) (le_n _))
    as [t [G [B [_ [_ O]]]]].
  unfold build. rewrite G. cbn [option_map]. exists (observe (element xs) t).
  destruct (observed (element xs) t) as [_ [H E]].
  split;[reflexivity|]. split;[exact (H B)|]. rewrite E,O. apply read_stream. reflexivity.
Qed.
Theorem started pred s : exists t, build (map (item pred) (physical s))=Some t /\ holds pred s t.
Proof. apply built. Qed.
Print Assumptions started.

Theorem assignment t v : forall i,
  order (assignRow t i v)=writeItem (order t) i v.
Proof.
  induction t as [|l L n b r R];intro i;[now destruct i|].
  cbn [assignRow]. destruct (Nat.leb (nodes _) i) eqn:Z.
  - symmetry. apply write_beyond. rewrite order_size. now apply le_bool.
  - cbn [order]. destruct (Nat.eqb i (nodes l)) eqn:E.
    + apply eqb_true in E. cbn [order]. rewrite E,<-order_size. destruct v.
      symmetry. apply write_here.
    + destruct (Nat.ltb i (nodes l)) eqn:H.
      * cbn [order]. rewrite L,write_before;[reflexivity|]. rewrite order_size. now apply le_bool.
      * destruct (forward_index i (nodes l) E H) as [d D].
        cbn [order]. rewrite R,D.
        replace (S (nodes l)+d-nodes l-1) with d.
        2: { change (d=S (nodes l+d)-nodes l-1). rewrite plus_n_Sm,sub_plus. destruct d;reflexivity. }
        rewrite <- (order_size l),write_later. reflexivity.
Qed.
Lemma assignment_shape t v : forall i, levels (assignRow t i v)=levels t /\
  (balanced t -> balanced (assignRow t i v)).
Proof.
  induction t as [|l L n b r R];intro i;[auto|].
  cbn [assignRow]. destruct (Nat.leb _ _);[auto|].
  destruct (Nat.eqb _ _); [auto|]. cbn [balanced].
  destruct (Nat.ltb _ _); cbn [levels balanced].
  - destruct (L i) as [A B]. rewrite A. intuition.
  - destruct (R (i-nodes l-1)) as [A B]. rewrite A. intuition.
Qed.
Definition replaceRows limit t first count rows :=
  match count,rows with
  | 1,v::[]=>Some (assignRow t first v)
  | _,_=>match build rows with
    | None=>None
    | Some incoming=>match nativeSplice limit t (Some first) (Some count) incoming with
       | Some (out,_,_)=>Some out | None=>None end
    end
  end.
Theorem local_replace limit t pre old fresh post :
  balanced t -> order t=pre++old++post ->
  length (pre++old++post)<=limit -> length (pre++fresh++post)<=limit ->
  exists result,replaceRows limit t (length pre) (length old) fresh=Some result /\
    balanced result /\ order result=pre++fresh++post.
Proof.
  intros B O T U.
  destruct (built fresh) as [inc [G [J K]]].
  assert (N:nodes inc=length fresh) by (rewrite <-order_size,K;reflexivity).
  assert (C:nodes t=length pre+length old+length post).
  { rewrite <-order_size,O,!length_app,assoc. reflexivity. }
  assert (A:length pre<=nodes t).
  { rewrite C,<-assoc. apply plus_left. }
  assert (R:length old<=nodes t-length pre).
  { rewrite C,<-assoc,sub_plus. apply plus_left. }
  destruct (@splice_correct t _ _ inc B J A R) as [out [d [w [P [X [_ [Y _]]]]]]].
  rewrite O,K in Y.
  destruct (keep_rows pre (old++post)) as [F H].
  rewrite F,H,(proj2 (keep_rows old post)) in Y.
  assert (Q:nativeSplice limit t (Some (length pre)) (Some (length old)) inc=Some (out,d,w)).
  { unfold nativeSplice. rewrite N,C. rewrite !length_app,assoc in T.
    rewrite !length_app,(comm (length fresh) (length post)),assoc in U.
    rewrite (size_legal _ _ _ _ _ (proj1 (le_bool _ _) T) (proj1 (le_bool _ _) U)). exact P. }
  unfold replaceRows. rewrite G,Q. destruct old as [|a [|b old]],fresh as [|v [|u fresh]];
    try (exists out;split;[reflexivity|auto]).
  exists (assignRow t (length pre) v). split;[reflexivity|].
  split;[exact (proj2 (assignment_shape t v _) B)|].
  rewrite assignment,O. cbn [app]. apply write_here.
Qed.
Print Assumptions local_replace.

Definition updated pred := applyRows replaceRows (item pred).
Theorem after_splice pred limit t l old v r :
  holds pred (l++old++r) t ->
  S (length (l++old++r))<=limit -> S (length (l++v++r))<=limit ->
  exists result, updated pred limit t l old v r=Some result /\ holds pred (l++v++r) result.
Proof.
  apply (@preserve_rows Item Tree balanced order replaceRows (item pred) limit t l old v r).
  intros. now apply local_replace.
Qed.

Require Import SourceRows DirectUpdate.
Definition writeIndex predicate limit d tree sel payload :=
  let src:=units (source d) in
  match bounds (source d) sel with
  | None => Some tree
  | Some (pos,n) =>
    if writable limit (source d) pos n payload then
      updated predicate (S limit) tree (firstn pos src) (selected src pos n)
                    (units payload) (skipn (pos+n) src)
    else Some tree
  end.
Theorem measured_edit pred limit d t sel v :
  holds pred (units (source d)) t -> size (source d)<=limit ->
  exists next, writeIndex pred limit d t sel v=Some next /\
               holds pred (units (source (issue limit d sel v))) next.
Proof.
  intros T M. rewrite issue_refines.
  unfold writeIndex,change.
  destruct (bounds (source d) sel) as [[a n]|]; [|exists t;now split].
  destruct (writable _ _ _ _ _) eqn:W;[|exists t;now split].
  pose proof (decompose_at (units (source d)) a n) as E.
  set (s:=units (source d)) in *. set (l:=firstn a s).
  set (r:=skipn (a+n) s). set (x:=selected s a n).
  change (s=l++x++r) in E.
  assert (O:holds pred (l++x++r) t) by (now rewrite <-E).
  assert (A:S (length (l++x++r))<=S limit) by (rewrite <-E; now apply le_n_S).
  unfold writable in W. apply Damage.andb_iff in W. destruct W as [K _].
  pose proof (@size_at a n s (units v) limit K) as Z.
  destruct (@after_splice pred (S limit) t l x (units v) r O A (le_n_S _ _ Z))
    as [u [P T1]].
  fold l x r. rewrite P. exists u. split; [reflexivity|].
  change (holds pred (units (spliceString (source d) a n v)) u).
  rewrite valid_splice. exact T1.
Qed.
Print Assumptions measured_edit.
