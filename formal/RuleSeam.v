(* Remove the abstract legal-UTF-16-cut premise on normalized rule
   rows. The source may contain surrogate code units in either wing.
   Only the boundary before a literal LF needs the CR distinction. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Native NativeEdit Operations StringEditor Rank Balance
 RuleProgram RuleOwnerProgram RuleOwnership RuleWrite BreakProgram BreakOwnership.
Require ScopeBoundaries Middle DelimiterCuts Bridge.

Definition plain c:=c<128 /\ c<>13.
Definition clean s:=forall c,DelimiterCuts.In c s -> plain c.
Lemma spelling_plain m n s :
 Spelling m n s -> clean s.
Proof.
 intro H. induction H.
 - intros x X. contradiction.
 - intros x [E|I].
   + subst x. destruct H as [->|[->|[_ ->]]];split;try discriminate;apply le_bool;reflexivity.
   + exact (IHSpelling _ I).
 - intros x [E|I].
   + subst x. destruct H as [->|[->| ->]];split;try discriminate;apply le_bool;reflexivity.
   + exact (IHSpelling _ I).
Qed.
Lemma accepted_plain s : candidate s=true -> clean s /\ s<>[].
Proof.
 intro H. split;[apply (spelling_plain 0 0 s (proj1 (spelling_exact 0 0 s) H))|intro E;subst;discriminate].
Qed.
Lemma feeds_clean n : clean (breaks n).
Proof.
 induction n;intros c H;[contradiction|].
 destruct H as [<-|H];[split;[apply le_bool;reflexivity|discriminate]|now apply IHn].
Qed.
Lemma join_clean a b : clean a -> clean b -> clean (a++b).
Proof.
 induction a as [|c t IH];intros A B;[exact B|].
 intros x [E|I];[exact (A x (or_introl E))|].
 exact (IH (fun z H=>A z (or_intror H)) B x I).
Qed.
Lemma first_safe l c rest :
 plain c -> (get (l++c::rest) (length l-1)<>13 \/ c<>LF \/ l=[]) ->
 seam (l++c::rest) (length l)=true.
Proof.
 intros [P _] H. destruct H as [A|[A| ->]];try reflexivity;
 unfold seam;rewrite length_app,not_beyond_start;
 assert (G:get (l++c::rest) (length l)=c) by (unfold get;now rewrite drop_prefix);
 rewrite G;
 assert (B:low c=false) by
   (unfold low;destruct (Nat.leb 56320 c) eqn:X;[|reflexivity];
    apply le_bool in X;exfalso;apply (@Bridge.no_cycle c);
    eapply trans;[exact P|];eapply trans;[|exact X];apply le_bool;reflexivity).
 - assert (N:Nat.eqb (get (l++c::rest) (length l-1)) 13=false)
    by (destruct (Nat.eqb _ _) eqn:E;[exfalso;apply A;now apply eqb_true|reflexivity]).
   rewrite N,B. now destruct (high _),(Nat.eqb (length l) 0),(Nat.eqb _ (_+_)).
 - assert (N:Nat.eqb c 10=false)
    by (destruct (Nat.eqb _ _) eqn:E;[exfalso;apply A;now apply eqb_true|reflexivity]).
   rewrite N,B. now destruct (high _),(Nat.eqb _ 13),(Nat.eqb (length l) 0),(Nat.eqb _ (_+_)).
Qed.
Lemma last_safe l c rest : plain c -> seam (l++c::rest) (length l+1)=true.
Proof.
 intros [P N]. unfold seam. rewrite length_app. cbn [length].
 assert (Z:length l+1=S (length l)) by now rewrite <-plus_n_Sm,<-plus_n_O.
 rewrite Z,<-plus_n_Sm.
 assert (A:Nat.ltb (S (length l+length rest)) (S (length l))=false)
   by (exact (not_beyond_start (length l) (length rest))).
 rewrite A. assert (G:get (l++c::rest) (S (length l)-1)=c).
 { replace (S (length l)-1) with (length l) by (destruct (length l);reflexivity).
   unfold get. now rewrite drop_prefix. }
 rewrite G.
 assert (B:high c=false) by
   (unfold high;destruct (Nat.leb 55296 c) eqn:X;[|reflexivity];
    apply le_bool in X;exfalso;apply (@Bridge.no_cycle c);
    eapply trans;[exact P|];eapply trans;[|exact X];apply le_bool;reflexivity).
 assert (K:Nat.eqb c 13=false) by (destruct (Nat.eqb _ _) eqn:E;[exfalso;apply N;now apply eqb_true|reflexivity]).
 rewrite B,K. destruct (orb (Nat.eqb (S (length l)) 0) (Nat.eqb (S (length l)) (S (length l+length rest))));reflexivity.
Qed.

Lemma final_char s : clean s -> s<>[] ->
 exists start c,s=start++[c] /\ plain c.
Proof.
 induction s as [|x t IH];[contradiction|].
 intros H N. destruct t as [|v t].
 - exists [],x. split;[reflexivity|apply H;now left].
 - destruct (IH (fun c U=>H c (or_intror U)) ltac:(discriminate)) as [l [c [E V]]].
   exists (x::l),c. split;[now rewrite E|exact V].
Qed.
Lemma safe_right l s r : clean s -> s<>[] ->
 seam (l++s++r) (length l+length s)=true.
Proof.
 intros H N. destruct (@final_char s H N) as [pre [c [-> P]]].
 rewrite length_app,assoc,<-app_assoc,app_assoc,app_assoc,<-length_app.
 rewrite <- (app_assoc (l++pre) [c] r). exact (@last_safe (l++pre) c r P).
Qed.
Theorem real_rule_write l marker r a b prior following terminal :
 candidate marker=true ->
 let old:=breaks a++marker++breaks b in
 let new:=replacement prior following terminal a b in
 let src:=l++old++r in
 get src (length l-1)<>13 ->
 let plan:=Change l old new (Tail r) in
 submitAll src 0 plan (Some (0,[]))=Some (l++new++r) /\
 splice (l++new++r) (length l) (length new) old=src.
Proof.
 intros H old new src C plan. destruct (@accepted_plain marker H) as [M V].
 assert (N:old<>[]) by (unfold old;destruct a,marker;try discriminate;contradiction).
 assert (P:clean old) by (unfold old;apply join_clean;[apply feeds_clean|now apply join_clean;auto using feeds_clean]).
 assert (K:seam src (length l)=true).
 { unfold src in *. destruct old as [|x t];[contradiction|].
   apply first_safe;[apply P;now left|now left]. }
 split.
 - apply (native_all_edits plan). exact (conj K (conj (@safe_right l old r P N) I)).
 - apply write_exact.
Qed.
Print Assumptions real_rule_write.
