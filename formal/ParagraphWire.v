(* The DTD of an authored heading, list or quote is outside the lettering
   runs. Index one is never assumed to be the first item in a list. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance Bridge
 Restriction Selection SparseReplay Metadata BoundarySearch ContainerProgram RuleOwnerProgram
 SourceLex ParagraphKernel ParagraphProgram.
Require RuleWrite ImageTarget InlineScope SourceBlocks.
Set Implicit Arguments.

Theorem actual_rank size k items matchBlock :
 k<size -> matchBlock k=true ->
 (forall i, i<size -> items i=Nat.ltb i k) ->
 rank items matchBlock size=Some k.
Proof.
 intros B M Q. unfold rank.
 assert (K:cutAt items 0 size k).
 { split;[apply le_0_n|]. split;[exact (le_S_n _ _ (le_S _ _ B))|]. intros i _ I. exact (Q _ I). }
 rewrite (@partition_cut items (S size) 0 size k K).
 - apply le_bool in B. unfold Nat.ltb. now rewrite B,M.
 - destruct size;apply le_n.
Qed.
Theorem rank_is_checked less same size k :
 rank less same size=Some k -> k<size /\ same k=true.
Proof.
 unfold rank. destruct (partition _ _ _ _) as [n|];[|discriminate].
 destruct (Nat.ltb n size) eqn:H;[|discriminate]. destruct (same n) eqn:E;[|discriminate].
 intro K. injection K as K. subst n. split;[apply le_bool,H|exact E].
Qed.
Lemma maximum a b : b<=Nat.max a b /\ a<=Nat.max a b.
Proof.
 revert b. induction a;intros [|b];cbn;auto using le_0_n,le_n.
 split;apply le_n_S;apply IHa.
Qed.
Lemma quoted_count q s :
 countIf (Nat.eqb 10) (quoted q++s)=countIf (Nat.eqb 10) s.
Proof. induction q;[reflexivity|exact IHq]. Qed.
Lemma separators q n :
 countIf (Nat.eqb 10) (padding q n)=n.
Proof.
 induction n;[reflexivity|]. cbn [padding]. rewrite quoted_count.
 change (S (countIf (Nat.eqb 10) (padding q n))=S n). now rewrite IHn.
Qed.
Theorem between_exact l r hard q d n :
 let k:=countIf (Nat.eqb 10) (ParagraphProgram.between l r hard q d n) in
 k=separator l r hard (Nat.eqb q d) n /\ k-2=n /\
 (k=1 <-> n=0 /\ ((l=KBody /\ r=KBody /\ hard=true) \/ (l=KItem /\ r=KItem /\ q=d))).
Proof.
 unfold ParagraphProgram.between.
 cbn [countIf Nat.eqb].
 rewrite separators. unfold separator.
 destruct n as [|n].
 - assert (P:structural hard (ordinary l) (ordinary r) (item l) (item r) (Nat.eqb q d)=true <->
     (l=KBody /\ r=KBody /\ hard=true) \/ (l=KItem /\ r=KItem /\ q=d)).
   { unfold structural. split.
     - intros H. destruct (andb (andb hard (ordinary l)) (ordinary r)) eqn:B.
       + left. destruct hard;[|discriminate]. destruct l;try discriminate. destruct r;try discriminate. auto.
       + right. destruct l;try discriminate. destruct r;try discriminate. cbn [item orb andb] in H.
         apply eqb_true in H. auto.
     - intros [[-> [-> ->]]|[-> [-> ->]]];[reflexivity|]. rewrite self_equal. now destruct hard. }
   cbn [Nat.eqb]. destruct (structural _ _ _ _ _ _) eqn:E.
   + repeat split;auto;apply P;reflexivity.
   + repeat split;try discriminate. intros [_ Q]. apply P in Q. discriminate.
 - cbn [Nat.eqb Nat.sub Nat.add]. intuition discriminate.
Qed.
Theorem eof_exact k closed blanks : 0<blanks ->
 let owner:=if andb closed (negb (Nat.eqb blanks 0)) then KCode else k in
 reopenCount owner (finish k closed blanks)=blanks.
Proof. exact (RuleWrite.terminal_exact _ _). Qed.

Lemma quote_step d s :
 quote (ContainerProgram.pos (quoted (S d)++s) 0 0)=Some (ContainerProgram.pos (quoted d++s) 0 0).
Proof. reflexivity. Qed.
Lemma all_quotes d path s :
 stay (repeatChar 0 d++path) (ContainerProgram.pos (quoted d++s) 0 0)=
 let obs:=stay path (ContainerProgram.pos s 0 0) in
 descended (repeatChar 0 d++kept obs) (position obs) (complete obs).
Proof.
 induction d as [|d IH].
 - cbn [quoted repeatChar app]. now destruct (stay path _).
 - cbn [repeatChar app stay follow]. rewrite quote_step, IH. reflexivity.
Qed.
Lemma zero_sub_same c : c-c=0. Proof. exact (cancel_end 0 c). Qed.
Lemma indent_spaces n col base payload :
 indentItem base (col+n) col (repeatChar 32 n++payload)=Some (ContainerProgram.pos payload (base+(col+n)) 0).
Proof.
 revert col. induction n as [|n IH];intro col.
 - rewrite <-plus_n_O. destruct payload;cbn [repeatChar app indentItem];
   rewrite ?(@zero_sub_same col),?never_self;reflexivity.
 - cbn [repeatChar app indentItem]. assert (K:Nat.ltb col (col+S n)=true).
   { apply le_bool. rewrite <-plus_n_Sm. apply le_n_S,plus_left. }
   rewrite K. change (indentItem base (col+S n) (base+col+1-base) (repeatChar 32 n++payload)=Some (ContainerProgram.pos payload (base+(col+S n)) 0)).
   rewrite <-assoc,sub_plus,<-plus_n_Sm. replace (col+1) with (S col) by (now rewrite <-plus_n_Sm,<-plus_n_O).
   exact (IH (S col)).
Qed.
Theorem continuation_exact depth n payload :
 let widths:=repeatChar 0 depth++[S n] in
 stay widths (ContainerProgram.pos (continuation depth (S n) payload) 0 0)=
 descended widths (ContainerProgram.pos payload (S n) 0) true.
Proof.
 unfold continuation. rewrite all_quotes. cbn [stay follow].
 pose proof (@indent_spaces (S n) 0 0 payload) as E. cbn [Nat.add] in E. cbn [column spare pendingText]. rewrite E. reflexivity.
Qed.
Lemma column_above_parent tabs parent m :
 parent<=columnOf tabs parent m /\ 4*tabs<=columnOf tabs parent m.
Proof.
 unfold columnOf,indent. destruct (maximum (4*tabs) parent).
 split;eapply trans;[exact H|apply plus_left|exact H0|apply plus_left].
Qed.
Lemma run_hashes n payload : equalRun 35 (heading n payload)=n.
Proof. induction n;[reflexivity|exact (f_equal S IHn)]. Qed.
Lemma heading_title n payload : skipn n (heading n payload)=32::payload.
Proof. induction n;[reflexivity|exact IHn]. Qed.
Lemma slash_run n s : equalRun 92 (InlineScope.slashPairs n++s)=
 length (InlineScope.slashPairs n)+equalRun 92 s.
Proof. induction n;[reflexivity|exact (f_equal S (f_equal S IHn))]. Qed.
Theorem escaped_pairs n line : escapedEnd line=false ->
 syntheticBreak false (escapedEnd (line++InlineScope.slashPairs n))=true /\
 syntheticBreak false (escapedEnd (line++InlineScope.slashPairs n++[92]))=false.
Proof.
 unfold escapedEnd. rewrite !ImageTarget.back_join.
 assert (E:reverseText (InlineScope.slashPairs n)=InlineScope.slashPairs n).
 { induction n;[reflexivity|]. change (reverseText ((92::[92])++InlineScope.slashPairs n)=InlineScope.slashPairs (S n)).
   rewrite ImageTarget.back_join,IHn. change (InlineScope.slashPairs n++92::[92]=92::92::InlineScope.slashPairs n).
   clear IHn. induction n;[reflexivity|exact (f_equal (cons 92) (f_equal (cons 92) IHn))]. }
 rewrite E. intro H. clear E. generalize (reverseText line) H. clear H. intros s H.
 induction n;[|exact IHn]. cbn [InlineScope.slashPairs app].
 change (syntheticBreak false (Nat.odd (equalRun 92 s))=true /\
         syntheticBreak false (Nat.odd (S (equalRun 92 s)))=false).
 generalize (equalRun 92 s) H. clear H. intros k. revert k. fix IH 1. intros [|[|k]] X;
 [split;reflexivity|discriminate|exact (IH k X)].
Qed.
Print Assumptions actual_rank.
Print Assumptions between_exact.
Print Assumptions continuation_exact.
Print Assumptions escaped_pairs.
