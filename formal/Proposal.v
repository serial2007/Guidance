(* Cursor pairs have distinct coordinate systems. The incoming list and
   the candidate text are both untrusted. RangeBuilder receives only the
   replacement substring. Retained text always comes from old. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Native Operations Rendering StringEditor NativeEdit
  Damage Selection IndexedRows Pieces Reload.
Set Implicit Arguments.

Fixpoint scoped (allow:nat->nat->bool) base p :=
  match p with
  | Tail _=>True
  | Change keep old _ more =>
    let a:=base+length keep in
    allow a (length old)=true /\ scoped allow (a+length old) more
  end.
(* Positive direction, arbitrary number of edits, independently sized
   changed runs, including empty insertions and equal-length rewrites. *)
Theorem stage_complete p allow : forall l r,
  legal (l++before p) (length l) p ->
  scoped allow (length l) p ->
  stageRanges (l++before p) (r++after p) allow (instructions (length l) (length r) p)
    (length l) (length r) r=Some (r++after p).
Proof.
  induction p as [tail|k d v more IH];intros l r.
  - cbn [instructions before after stageRanges nativeCommit].
    rewrite !drop_prefix. destruct (sameText _ _);[reflexivity|contradiction].
  - cbn [legal scoped instructions before after stageRanges].
    intros [L [R F]] [A B]. rewrite delta_in_bounds, !sub_plus,!copy_exact,!slice_next,A.
    destruct (sameText k k);[|contradiction].
    rewrite (native_emit l k d (before more) r v L R).
    specialize (IH (l++k++d) (r++k++v)).
    rewrite !length_app,<- !app_assoc,!assoc in IH. now apply IH.
Qed.

Theorem staged_exact old new allow ds : forall x y out,
  stageRanges old new allow ds x y (firstn y new)=Some out -> out=new.
Proof.
  induction ds as [|[[[[a b] n] k]|] rest IH];intros x y out;[| |discriminate].
  - cbn [stageRanges nativeCommit]. destruct (sameText _ _) as [T|T];[|discriminate].
    rewrite T,take_drop. now intro H;injection H.
  - cbn [stageRanges]. destruct (acceptsDelta _ _ _ _ _ _ _ _) eqn:D;[|discriminate].
    destruct (sameText _ _) as [P|P];[|discriminate].
    destruct (allow a n);[|discriminate]. unfold nativeReplace.
    destruct (permits _ _ _ _), (seam old a),(seam old (a+n));try discriminate.
    unfold acceptsDelta in D. apply andb_iff in D. destruct D as [D _].
    apply andb_iff in D. destruct D as [_ Y].
    unfold selected at 1 in P. rewrite P, app_assoc, <-concat_firstn,
      (split_order _ _ Y),<-concat_firstn. apply IH.
Qed.

Theorem stage_proposal p allow :
  legal (before p) 0 p -> scoped allow 0 p ->
  stageRanges (before p) (after p) allow (instructions 0 0 p) 0 0 []=Some (after p).
Proof. exact (stage_complete p allow [] []). Qed.
Print Assumptions stage_proposal.
Print Assumptions staged_exact.

(* Recover a partition certificate from an arbitrary successful call.
   Each (old offset,old width) must occur in the caller's independent
   grant set. There is no assumption that ds came from instructions. *)
Theorem extract_partition old new allow ds : forall x y accumulated result,
  stageRanges old new allow ds x y accumulated=Some result ->
  exists p, before p=skipn x old /\ after p=skipn y new /\
            legal old x p /\ scoped allow x p /\ instructions x y p=ds.
Proof.
  induction ds as [|[[[[a b] n] k]|] rest IH];intros x y accumulated result;[| |discriminate].
  - cbn [stageRanges]. destruct (sameText _ _) as [T|T];[|discriminate].
    intro. exists (Tail (skipn x old)). repeat split;assumption.
  - cbn [stageRanges]. destruct (acceptsDelta _ _ _ _ _ _ _ _) eqn:D;[|discriminate].
    destruct (sameText _ _) as [P|P];[|discriminate].
    destruct (allow a n) eqn:A;[|discriminate]. unfold nativeReplace.
    destruct (permits _ _ _ _), (seam old a) eqn:L,(seam old (a+n)) eqn:R;try discriminate.
    intro H. destruct (IH _ _ _ _ H) as [p [X [Y [Z [Q M]]]]].
    unfold acceptsDelta in D. apply andb_iff in D. destruct D as [D E].
    apply andb_iff in D,E. destruct D as [U V]. destruct E as [W _].
    apply andb_iff in W. destruct W as [I J].
    assert (S:forall (t:Text) i j, Nat.leb (i+j) (length t)=true -> length (selected t i j)=j).
    { intros t i j K. unfold selected. apply keep_length.
      rewrite consumed;[now apply suffix_fits|exact (leb_chain _ _ _ (le_plus _ _) K)]. }
    pose proof (split_order _ _ U) as C. pose proof (split_order _ _ V) as B.
    assert (F:Nat.leb (x+(a-x)) (length old)=true)
      by (rewrite C;exact (leb_chain _ _ _ (le_plus _ _) I)).
    exists (Change (selected old x (a-x)) (selected old a n) (selected new b k) p).
    assert (Sz:length (selected old x (a-x))=b-y).
    { rewrite P. apply S. rewrite B. exact (leb_chain _ _ _ (le_plus _ _) J). }
    cbn [before after legal scoped instructions].
    rewrite X,Y,(S _ _ _ F),(S _ _ _ I),(S _ _ _ J),C.
    rewrite (S _ _ _ F) in Sz. replace (y+(a-x)) with b by congruence. rewrite M.
    split.
    + rewrite <- concat_skipn. pose proof (concat_skipn old x (a-x)) as G. now rewrite C in G.
    + rewrite P,<-concat_skipn. pose proof (concat_skipn new y (b-y)) as G.
      rewrite B in G. auto.
Qed.
Theorem one_authority old new allow ds result :
  stageRanges old new allow ds 0 0 []=Some result ->
  result=new /\ exists p, before p=old /\ after p=new /\ legal old 0 p /\ scoped allow 0 p.
Proof.
  intro H. split.
  - exact (@staged_exact old new allow ds 0 0 result H).
  - destruct (@extract_partition old new allow ds 0 0 [] result H) as [p [P [Q [L [A _]]]]].
    exists p. auto.
Qed.
Print Assumptions one_authority.
