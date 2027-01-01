(* MD4C may decline any candidate. The collector must preserve the
   longest certified prefix, leave the remainder available, and never
   accept a span crossing a visible row. This is independent of the
   languages and spellings of labels or destinations. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rank Balance StringEditor Restriction Damage
 SourceLex ReferenceProgram ReferenceSearch.
Require InlineScope CallbackProgram CallbackRows SourceBlocks ParserBytesProgram
 ParserBytes ParserPositions References ScopeBoundaries DelimiterCuts.

Lemma delimiter_join x y :
 marker (x++LF::y)=orb (marker x) (marker y).
Proof.
 unfold marker. induction x as [|c t IH];[reflexivity|].
 destruct t as [|d t];cbn [app InlineScope.hasPair] in *.
 - now destruct (Nat.eqb c 93).
 - rewrite IH. now destruct (Nat.eqb c 93),(Nat.eqb d 58).
Qed.
Lemma marker_cons h t :
 marker (textOf (h::t))=orb (marker (data h)) (marker (textOf t)).
Proof.
 destruct t as [|l t].
 - change (marker (data h++[])=orb (marker (data h)) false).
   rewrite ScopeBoundaries.append_nil. now destruct (marker (data h)).
 - change (marker (data h++LF::textOf (l::t))=orb (marker (data h)) (marker (textOf (l::t)))). apply delimiter_join.
Qed.
Lemma shrink n ls :
 marker (textOf (firstn (S n) ls))=false ->
 marker (textOf (firstn n ls))=false.
Proof.
 revert ls. induction n;intros [|l t];try reflexivity.
 cbn [firstn]. rewrite !marker_cons. destruct (marker (data l));[discriminate|exact (IHn t)].
Qed.
Lemma markerless ls k n : k<=n -> marker (textOf (firstn n ls))=false ->
 marker (textOf (firstn k ls))=false.
Proof. intro L. induction L;auto using shrink. Qed.
Lemma limit_bound ls : limit ls<=length ls.
Proof.
 induction ls as [|h t IH];[apply le_n|].
 cbn [limit length]. destruct (invisible h);auto using le_n_S,le_0_n.
Qed.
Lemma starts_invisible h : head h=true -> invisible h=true.
Proof.
 unfold head,invisible,blank. destruct (ink h);[discriminate|].
 destruct (leftTrim _);[discriminate|reflexivity].
Qed.

Definition Valid read ls k := 0<k /\ k<=limit ls /\ accepted (offer read ls k)=true.
Definition Best read ls n answer :=
 answer<=n /\ (answer=0 \/ accepted (offer read ls answer)=true) /\
 forall k, k<=n -> accepted (offer read ls k)=true -> k<=answer.
Theorem longest_exact read ls n : Best read ls n (longest read ls n).
Proof.
 induction n as [|n IH].
 - split;[apply le_n|]. split;[now left|auto].
 - cbn [longest]. set (r:=offer read ls (S n)).
   destruct (hasMarker r) eqn:M.
   + destruct (accepted r) eqn:E.
     * split;[apply le_n|]. split;[right;exact E|auto].
     * destruct IH as [B [G P]]. split;[now apply le_S|].
       split;[exact G|]. intros k L A. inversion L;[subst k;change (accepted r=true) in A;congruence|now apply P].
   + split;[apply le_0_n|]. split;[now left|].
     intros k L A. change (marker (textOf (firstn (S n) ls))=false) in M.
     apply andb_iff in A. destruct A as [H _].
     change (marker (textOf (firstn k ls))=true) in H.
     rewrite (markerless ls k (S n) L M) in H. discriminate.
Qed.
Theorem select_exact read h t : head h=true ->
 let ls:=h::t in let n:=select read ls in
 (n=0 <-> forall k,~Valid read ls k) /\
 (n<>0 -> Valid read ls n /\ forall k,Valid read ls k -> k<=n).
Proof.
 intros H ls n. assert (E:n=longest read ls (limit ls)).
 { change ((if head h then longest read ls (limit ls) else 0)=longest read ls (limit ls)). now rewrite H. }
 rewrite E. destruct (longest_exact read ls (limit ls)) as [B [G P]].
 split.
 - split.
   + intros Z k [V [L A]]. specialize (P k L A). rewrite Z in P.
     pose proof (trans V P) as X. inversion X.
   + intro N. destruct G as [Z|A];[exact Z|].
     destruct (longest _ _ _) as [|v] eqn:D;[reflexivity|].
     apply False_rect. apply (N (S v)). split;[apply le_n_S,le_0_n|now split].
 - intros Z. split.
   + split;[destruct (longest _ _ _);[contradiction|apply le_n_S,le_0_n]|].
     split;[exact B|]. now destruct G.
   + intros k [_ [L A]]. now apply P.
Qed.

Inductive Collect read : list Line -> list Run -> Prop :=
 | Exhausted : Collect read [] []
 | Continue h t out :
    (head h=false \/ forall k,~Valid read (h::t) k) ->
    Collect read t out -> Collect read (h::t) out
 | Publish h t k out :
    head h=true -> Valid read (h::t) k ->
    (forall n,Valid read (h::t) n -> n<=k) ->
    Collect read (skipn k (h::t)) out ->
    Collect read (h::t) (offer read (h::t) k::out).

Lemma skip_n n ls : length (skipn n (ls:list Line))<=length ls.
Proof.
 revert ls. induction n;intros [|h t];try apply le_n.
 cbn [skipn length]. now apply le_S.
Qed.
Lemma ignore_region read ls out :
 marker (textOf (firstn (limit ls) ls))=false ->
 Collect read (skipn (limit ls) ls) out -> Collect read ls out.
Proof.
 induction ls as [|h t IH];intros M D;[exact D|].
 destruct (invisible h) eqn:I.
 - apply Continue.
   + right. intros k [_ [A B]]. apply andb_iff in B as [F _].
     change (marker (textOf (firstn k (h::t)))=true) in F.
     rewrite (markerless _ _ _ A M) in F. discriminate.
   + cbn [limit] in M,D. rewrite I in M,D. cbn [firstn skipn] in M,D.
     rewrite marker_cons in M. destruct (marker (data h));[discriminate|now apply IH].
 - cbn [limit] in D. rewrite I in D. exact D.
Qed.
Theorem harvest_complete read fuel : forall ls,length ls<=fuel ->
 Collect read ls (harvest read fuel ls).
Proof.
 induction fuel as [|fuel IH];intros [|h t] L;try apply Exhausted;[inversion L|].
 cbn [harvest]. apply le_S_n in L.
 destruct (head h) eqn:H;[|apply Continue;[now left|now apply IH]].
 pose proof (starts_invisible h H) as I.
 destruct (marker (textOf _)) eqn:M.
 - pose proof (select_exact read h t H) as [N V].
   cbn [select] in N,V. rewrite H in N,V.
   destruct (longest _ _ _) as [|k] eqn:D.
   + apply Continue;[right;now apply N|now apply IH].
   + destruct (V ltac:(discriminate)) as [G P].
     apply Publish;[exact H|exact G|exact P|]. apply IH.
     exact (trans (skip_n k t) L).
 - apply ignore_region;[exact M|].
   cbn [limit]. rewrite I. apply IH. exact (trans (skip_n (limit t) t) L).
Qed.

Lemma published_rank read h t k :
 head h=true -> Valid read (h::t) k ->
 (forall n,Valid read (h::t) n -> n<=k) -> select read (h::t)=k.
Proof.
 intros H V M. destruct (select_exact read h t H) as [N G].
 assert (B:select read (h::t)<>0) by (intro Z;exact (proj1 N Z k V)).
 destruct (G B) as [A P]. apply both_way;[apply M|apply P];assumption.
Qed.
Theorem harvest_unique read ls out :
 Collect read ls out -> forall other,Collect read ls other -> out=other.
Proof.
 intro H. induction H as [|h t out N C IH|h t k out A V M C IH];intros other D;inversion D;subst;auto.
 - destruct N as [F|F];[congruence|]. exfalso. eapply F;eassumption.
 - match goal with T:head h=false \/ _ |- _ =>destruct T as [F|F];[congruence|exfalso;exact (F k V)] end.
 - match goal with W:Valid read (h::t) ?n,P:forall x,Valid read (h::t) x -> x<=?n |- _ =>
     let E:=fresh in assert (E:n=k) by (apply both_way;[exact (M n W)|exact (P k V)]);subst n end.
   f_equal. now apply IH.
Qed.

Lemma all_accepted read ls out : Collect read ls out -> catalog out=out.
Proof.
 intro D. induction D;try assumption;[reflexivity|].
 match goal with H:Valid _ _ _|-_=>destruct H as [_ [_ A]] end.
 cbn [catalog]. now rewrite A,IHD.
Qed.
Theorem declarations_from_source read raw :
 let rows:=prepare read raw in
 let out:=declarations read raw in
 Collect read rows out /\
 (forall other,Collect read rows other -> out=other) /\
 catalog out=out /\ bind out=flat_map emitRun out.
Proof.
 intros rows out. assert (H:Collect read rows out) by (apply harvest_complete;apply le_n).
 split;[exact H|]. split;[now apply harvest_unique with (read:=read) (ls:=rows)|].
 pose proof (all_accepted _ _ _ H) as A. split;[exact A|].
 rewrite (proj1 (References.context_exact (fun _=>[]) out)). now rewrite A.
Qed.
Print Assumptions longest_exact.
Print Assumptions declarations_from_source.
