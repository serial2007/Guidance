(* A hidden field cannot borrow a closer from a visible suffix or
   cross the LF *after* the last target row. The original address of
   the last text event supplies the starting column. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations StringEditor Rank Restriction Balance Bridge
 SourceLex MathProgram InlineProgram TargetRowsProgram DelimiterLocation LocationLoop.
Require ParserBytes ParserBytesProgram InlineScope ReferenceProgram ReferenceChain.

Lemma rejected start h before ls :
 incoming start true h before ls=start.
Proof. destruct start;reflexivity. Qed.
Lemma no_second_row start br h before ls :
 suffix (skipn (ParserBytes.advance before) h)=[] ->
 incoming start br h before ls=start.
Proof. intro E. unfold incoming. rewrite E. now destruct (andb _ _). Qed.
Theorem no_column_drift start h first br ls :
 ParserBytes.bounded first ->
 let before:=ParserBytesProgram.encode first in
 suffix (skipn (length first) h)=[] ->
 incoming start br h before ls=start.
Proof.
 intros B before N. apply no_second_row. unfold before. now rewrite ParserBytes.advance_encode.
Qed.
Lemma tail_match h result : suffix h=result -> result<>[] ->
 exists l, h=l++93::result /\ (peek result=40 \/ peek result=91).
Proof.
 induction h as [|c h IH];intros E N;[subst;contradiction|].
 cbn [suffix] in E. destruct (andb _ _) eqn:G.
 - apply Damage.andb_iff in G as [C U]. apply eqb_true in C. subst c result.
   exists []. split;[reflexivity|]. destruct (Nat.eqb (peek h) 40) eqn:A;
     [left;now apply eqb_true|right;now apply eqb_true].
 - destruct (IH E N) as [l [L R]]. exists (c::l). rewrite L. now split.
Qed.

Lemma count_app x y : breaks (x++y)=breaks x+breaks y.
Proof.
 induction x as [|a x IH];[reflexivity|].
 unfold breaks in *. cbn [app countIf]. rewrite IH. now destruct (Nat.eqb LF a).
Qed.
Lemma count_bound s n : breaks (firstn n s)<=breaks s.
Proof. pose proof (count_app (firstn n s) (skipn n s)) as E.
 rewrite take_drop in E. rewrite E. apply plus_left.
Qed.
Fixpoint rows ls :=
 match ls with []=>True | l::t=>breaks l=0 /\ rows t end.
Lemma count_rows ls : rows ls -> breaks (following ls)=length ls.
Proof.
 induction ls as [|h t IH];[reflexivity|]. intros [H B].
 change (S (breaks (h++following t))=S (length t)).
 rewrite count_app,H. now rewrite IH.
Qed.
Theorem inside_group h ls :
 breaks h=0 -> rows ls -> crossed h ls<=length ls.
Proof.
 intros L R. unfold crossed. destruct (close _ _ _) as [k|];[|apply le_0_n].
 destruct (Nat.ltb _ _);[apply le_0_n|].
 eapply trans;[apply count_bound|]. rewrite count_app,L,(count_rows _ R). apply le_n.
Qed.

(* The lower_bound and the returned length use the same physical
   spelling, including any escaped closers and CSS-like quoted titles. *)
Theorem genuine_target h ls :
 0<crossed h ls ->
 let group:=h++following ls in
 exists n, length h<=n /\ PairAt (targetKind h) 0 group n /\
    crossed h ls=breaks (firstn n group) /\
    forall z, PairAt (targetKind h) 0 group z -> n=z.
Proof.
 unfold crossed. destruct (close _ _ _) as [n|] eqn:C;[|intro K;inversion K].
 destruct (Nat.ltb n (length h)) eqn:B;[intro K;inversion K|].
 intros _. exists n. split;[now apply less_true,le_bool in B|].
 split;[now apply paired|]. split;[reflexivity|].
 intros z Z. apply paired in Z. congruence.
Qed.
Theorem same_line_finished h ls n :
 close (targetKind h) 0 (h++following ls)=Some n ->
 n<length h -> crossed h ls=0.
Proof.
 intros C N. unfold crossed. rewrite C. apply le_bool in N.
 unfold Nat.ltb. now rewrite N.
Qed.
Theorem last_row n ink blank def :
 preserve true n (S n)=true /\
 keep false n (S n) ink blank def false=false.
Proof.
 unfold keep,preserve. rewrite before_next,NativeRank.plus_one,never_self.
 now destruct ink,blank,def.
Qed.
Theorem not_past n past ink blank def :
 past<=n -> keep false n past ink blank def false=false.
Proof.
 intro L. apply le_bool,less_false in L. unfold keep,preserve.
 rewrite L. now destruct ink,blank.
Qed.
Theorem stops_join i past ink blank def source head lf data h1 h2 b1 b2 rest p :
 past<=S i -> p<=lf ->
 let join:=keep false i past ink blank def false in
 ReferenceProgram.link source head lf (ReferenceProgram.edge data join h1 h2 b1 b2::rest) p=source p.
Proof.
 intros L P join. apply ReferenceChain.boundary;[|exact P].
 assert (E:join=false).
 { unfold join,keep,preserve. rewrite NativeRank.plus_one.
   apply le_bool,less_false in L. rewrite L.
   now destruct ink,blank,(Nat.ltb i past). }
 rewrite E. reflexivity.
Qed.
Print Assumptions genuine_target.
Print Assumptions inside_group.
Print Assumptions stops_join.
