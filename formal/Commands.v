(* Public command contracts. Executable terms for admission, the selected
   lexical field and the one published source slice come from C++.
   There is no restriction on signs, order, UTF-16 spelling or repetition. *)
From Corelib Require Import Lists.ListDef.
Require Import Kernel EditRender Native NativeEdit Operations StringEditor Rendering
               Selection Restriction Rank Balance RankSplice KeptRuns
               FenceProgram FenceLexer Language CommandProgram.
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
Print Assumptions arbitrary_slice.
Print Assumptions full_intent.

(* The start of the field follows a delimiter or horizontal padding.
   The end precedes more padding or LF. These are real seams even for
   unpaired surrogates elsewhere. CR belongs to physical file spelling,
   not to the LF-normalized header being edited. *)
Definition neutral c := andb (negb (high c)) (negb (Nat.eqb c 13)).
Definition endsWith (p:nat->bool) s :=
  exists pre x,s=pre++[x] /\ p x=true.
Lemma seam_after p r :
  endsWith neutral p -> seam (p++r) (length p)=true.
Proof.
  intros [l [x [E N]]]. unfold seam.
  rewrite length_app,not_beyond_start.
  assert (C:get (p++r) (length p-1)=x).
  { subst p. rewrite length_app,cancel_end,<-app_assoc. unfold get. now rewrite drop_prefix. }
  rewrite C. unfold neutral in N. unfold intactBoundary.
  destruct (high x), (Nat.eqb x 13);try discriminate.
  now destruct (Nat.eqb (length p) 0), (Nat.eqb (length p) (length p+length r)).
Qed.
Lemma allowed_end p next tail :
  endsWith (fun x=>negb (Nat.eqb x 13)) p ->
  low next=false -> seam (p++next::tail) (length p)=true.
Proof.
  intros [l [x [E N]]] L. unfold seam.
  rewrite length_app,not_beyond_start.
  assert (C:get (p++next::tail) (length p-1)=x).
  { subst p. rewrite length_app,cancel_end,<-app_assoc. unfold get. now rewrite drop_prefix. }
  assert (F:get (p++next::tail) (length p)=next) by (unfold get; now rewrite drop_prefix).
  rewrite C,F,L. unfold intactBoundary. destruct (Nat.eqb x 13);[discriminate|].
  now destruct (high x), (Nat.eqb (length p) 0), (Nat.eqb (length p) (length p+length (next::tail))).
Qed.

Fixpoint noCR (s:Text) :=
  match s with []=>true | x::xs=>if Nat.eqb x 13 then false else noCR xs end.
Lemma no_cr_after p s : noCR (p++s)=true -> noCR s=true.
Proof.
  induction p as [|x xs IH];[auto|]. cbn [app noCR].
  destruct (Nat.eqb x 13);[discriminate|exact IH].
Qed.
Lemma emptyTail (p:Text) : p++[]=p.
Proof. induction p;cbn;congruence. Qed.
Lemma extend_end (p s a b:Text) (test pred:nat->bool) :
  endsWith test p -> noCR s=true ->
  (forall x, Nat.eqb x 13=false -> pred x=true -> test x=true) ->
  takeWhile pred s=(a,b) -> endsWith test (p++a).
Proof.
  revert p a b. induction s as [|x xs IH];intros p a b P H T E.
  - injection E as A _. subst a. now rewrite emptyTail.
  - cbn [noCR] in H. destruct (Nat.eqb x 13) eqn:Q;[discriminate|].
    cbn [takeWhile] in E. destruct (pred x) eqn:B.
    + destruct (takeWhile pred xs) as [m n] eqn:M. injection E as A D. subst a b.
      change (endsWith test (p++[x]++m)). rewrite app_assoc.
      eapply IH;[|exact H|exact T|reflexivity].
      exists p,x. split;[reflexivity|now apply T].
    + injection E as A _. subst a. now rewrite emptyTail.
Qed.
Lemma blank_value x : blankUnit x=true -> x=32 \/ x=9.
Proof.
  unfold blankUnit. destruct (Nat.eqb x 32) eqn:A;[intro;left;now apply eqb_true|].
  intro H. right. now apply eqb_true.
Qed.
Lemma safe_right word r tail :
  endsWith (fun x=>negb (Nat.eqb x 13)) word -> stops content r ->
  seam (word++(r++LF::tail)) (length word)=true.
Proof.
  intros W H. destruct r as [|x xs];[apply allowed_end;auto;reflexivity|].
  change (negb (blankUnit x)=false) in H. destruct (blankUnit x) eqn:B;[|discriminate].
  apply allowed_end;[assumption|]. apply blank_value in B. now destruct B as [->| ->].
Qed.

Theorem language_commit limit p info rest value :
  endsWith neutral p -> noCR info=true ->
  length (p++info++LF::rest)<=limit ->
  length (p++editInfo info value++LF::rest)<=limit ->
  headerCall limit (p++info++LF::rest) (length p) info value =
    Some (p++editInfo info value++LF::rest).
Proof.
  intros P C. unfold headerCall,editInfo,field. fold content.
  pose proof (taken blankUnit info) as A.
  destruct (takeWhile blankUnit info) as [l more] eqn:L.
  destruct A as [A _].
  assert (B:endsWith neutral (p++l)).
  { eapply extend_end; [exact P|exact C| |exact L].
    intros x _ H. apply blank_value in H. now destruct H as [->| ->]. }
  pose proof (taken content more) as D.
  destruct (takeWhile content more) as [old r] eqn:R. destruct D as [D [K _]].
  assert (E:endsWith (fun x=>negb (Nat.eqb x 13)) ((p++l)++old)).
  { eapply extend_end;[| | |exact R].
    - destruct B as [u [x [Y H]]]. exists u,x. split;[assumption|].
      unfold neutral in H. destruct (high x);[discriminate|exact H].
    - apply (no_cr_after l). now rewrite <-A.
    - intros x X _. now rewrite X. }
  rewrite A,D. set (v:=spellLabel _ _).
  rewrite <- !app_assoc,(app_assoc p l), (app_assoc p l).
  rewrite (assoc (length p) (length l)), <-length_app.
  intros M N. apply full_intent; [exact M|exact N|apply seam_after;assumption|].
  rewrite <-length_app,app_assoc. now apply safe_right.
Qed.
Print Assumptions language_commit.

Theorem dialog_choice confirmed same first last :
  canApply confirmed same first last=true <->
  confirmed=true /\ same=false /\ first=true /\ last=true.
Proof. destruct confirmed,same,first,last;cbn;intuition discriminate. Qed.
Theorem not_stale editor liveDoc attached sameVersion loading sourceMode locked nullCursor fenced :
  observed editor liveDoc attached sameVersion loading sourceMode locked nullCursor fenced=true <->
  editor=true /\ liveDoc=true /\ attached=true /\ sameVersion=true /\
  loading=false /\ sourceMode=false /\ locked=false /\ nullCursor=false /\ fenced=true.
Proof.
  unfold observed. split.
  - intro H. repeat match goal with H : andb _ _=true |- _ =>
      apply Damage.andb_iff in H; destruct H end.
    repeat split; try assumption; now destruct loading,sourceMode,locked,nullCursor.
  - intros [-> [-> [-> [-> [-> [-> [-> [-> ->]]]]]]]]. reflexivity.
Qed.
Print Assumptions dialog_choice.
Print Assumptions not_stale.
