(* Public command contracts. Executable terms for admission, the selected
   lexical field and the one published source slice come from C++.
   There is no restriction on signs, order, UTF-16 spelling or repetition. *)
From Corelib Require Import Lists.ListDef.
Require Import Kernel EditRender Native NativeEdit Operations StringEditor Rendering Selection Restriction Rank Balance RankSplice KeptRuns FenceProgram FenceLexer CommandProgram.
Set Implicit Arguments.
Definition expected limit s first stop v :=
  match first,stop with
  | Offset p,Offset z =>
    if andb (andb (Nat.leb p z) (Nat.leb z (length s)))
      (andb (andb (Nat.leb (length s) limit) (Nat.leb (length s-(z-p)+length v) limit))
            (andb (seam s p) (seam s z)))
    then Some (firstn p s++v++skipn z s) else None
  | _,_=>None
  end.
Lemma constraints n p z k limit :
  orb (Nat.ltb z p) (negb (spliceable n p (z-p) k limit))=false <->
  p<=z /\ z<=n /\ n<=limit /\ n-(z-p)+k<=limit.
Proof.
  split.
  - destruct (Nat.ltb z p) eqn:L;[discriminate|].
    destruct (spliceable _ _ _ _ _) eqn:G;[|discriminate].
    apply less_true in L. apply capacity in G. destruct G as [A [B [C D]]].
    assert (E:z<=n).
    { apply le_bool. pose proof (@add_within p (z-p) n (proj1 (le_bool _ _) B)
          (proj1 (le_bool _ _) C)) as H. now rewrite (split_order p z L) in H. }
    apply le_bool in L. auto.
  - intros [A [B [C D]]]. rewrite (less_false _ _ (proj1 (le_bool _ _) A)).
    assert (K:z-p<=n-p) by (apply le_bool,sub_le;now apply le_bool).
    rewrite (proj2 (capacity _ _ _ _ _) (conj C (conj (trans A B) (conj K D)))). reflexivity.
Qed.
Lemma actual_valid n p z k limit :
  negb (orb (Nat.ltb z p) (negb (spliceable n p (z-p) k limit))) =
  andb (andb (Nat.leb p z) (Nat.leb z n))
       (andb (Nat.leb n limit) (Nat.leb (n-(z-p)+k) limit)).
Proof.
  set (test:=orb _ _). set (check:=andb _ _).
  assert (A:test=false <-> check=true).
  { unfold test,check. split.
    - intro G. apply constraints in G. destruct G as [L [R [N M]]].
      rewrite (proj1 (le_bool _ _) L),(proj1 (le_bool _ _) R),
        (proj1 (le_bool _ _) N),(proj1 (le_bool _ _) M). reflexivity.
    - intro G. apply Damage.andb_iff in G. destruct G as [L R].
      apply Damage.andb_iff in L,R. destruct L as [A B]. destruct R as [C D].
      apply constraints. repeat split; now apply le_bool. }
  destruct test,check;cbn;intuition discriminate.
Qed.

Theorem arbitrary_slice limit s first stop v :
  publishSlice limit s first stop v=expected limit s first stop v.
Proof.
  destruct first as [|a],stop as [|z];try reflexivity.
  cbn [publishSlice expected].
  pose proof (actual_valid (length s) a z (length v) limit) as G.
  set (test:=orb (Nat.ltb _ _) _) in *.
  assert (E:forall b c d e, andb b (andb c (andb d e)) =
                            andb (andb b c) (andb d e)).
  { intros [] [] [] [];reflexivity. }
  rewrite E,<-G.
  destruct test eqn:H;[reflexivity|].
  destruct (seam s a) eqn:L,(seam s z) eqn:R;try reflexivity.
  unfold test in H. apply constraints in H. destruct H as [A [B _]].
  pose proof (split_order a z (proj1 (le_bool _ _) A)) as P.
  assert (V:permits 0 (length s) a (z-a)=true).
  { unfold permits. rewrite (proj1 (le_bool _ _) (trans A B)).
    exact (sub_le _ _ a (proj1 (le_bool _ _) B)). }
  change (writtenSelection s a (z-a) (length v) (splice s a (z-a) v) =
          Some (firstn a s ++ v ++ skipn z s)).
  rewrite (@exact_selection s a (z-a) v V L ltac:(now rewrite P)).
  unfold splice. now rewrite P.
Qed.
Theorem full_intent limit (l x r v:Text) :
  let s:=l++x++r in
  length s<=limit -> length (l++v++r)<=limit ->
  seam s (length l)=true -> seam s (length l+length x)=true ->
  publishSlice limit s (Offset (length l)) (Offset (length l+length x)) v=Some (l++v++r).
Proof.
  cbn zeta. intros A B L R. rewrite arbitrary_slice.
  cbn [expected]. rewrite L,R,(proj1 (le_bool _ _) A),sub_plus,le_plus.
  rewrite keep_prefix,app_assoc, <-length_app,drop_prefix.
  rewrite !length_app, le_plus,<-assoc,cancel_middle.
  rewrite <-assoc, (comm (length r) (length v)).
  rewrite !length_app in B. now rewrite (proj1 (le_bool _ _) B).
Qed.

(* The start of the field follows a delimiter or horizontal padding.
   The end precedes more padding or LF. These are real seams even for
   unpaired surrogates elsewhere. CR belongs to physical file spelling,
   not to the LF-normalized header being edited. *)
Definition neutral c := andb (negb (high c)) (negb (Nat.eqb c 13)).
Definition endsWith (p:nat->bool) s :=
  exists pre x,s=pre++[x] /\ p x=true.

Fixpoint noCR (s:Text) :=
  match s with []=>true | x::xs=>if Nat.eqb x 13 then false else noCR xs end.
