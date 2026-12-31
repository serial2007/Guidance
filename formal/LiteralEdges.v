(* Prove the choices on the literal side, before inserting real block
   markers. No postcondition assumes the next atom is plain text. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations MathProgram SourceLex SourceMarkup SourceBlocks
 ContainerProgram Automatic LiteralProgram Damage Balance.

Lemma gap_exact rest :
 gap (isEmpty rest) (peek rest)=orb (isEmpty rest) (headIs horizontal rest).
Proof. destruct rest;reflexivity. Qed.

(* Compare the C++ flag set with the reader's case-folded grammar. *)
Lemma flags c :
 orb (orb (Nat.eqb c 32) (Nat.eqb c 88)) (Nat.eqb c 120)=
 orb (Nat.eqb c 32) (Nat.eqb (lowerChar c) 120).
Proof. do 121 (destruct c as [|c];[reflexivity|]). reflexivity. Qed.
Theorem checkbox_exact plain c rest :
 checkbox plain 91 c 93 (isEmpty rest) (peek rest)=
 andb plain (match taskBox (91::c::93::rest) with Some _=>true | None=>false end).
Proof.
 unfold checkbox. rewrite gap_exact,flags. cbn [taskBox].
 destruct plain, (orb (isEmpty rest) _), (orb (Nat.eqb c 32) _);reflexivity.
Qed.

(* A slash before [ would be a formula opener. Consume the decimal
   entity once, with an arbitrary suffix and reference environment. *)
Definition bracket : Text := 38::35::57::49::59::[].
Theorem protect_task refs prior c rest :
 let s:=bracket++c::93::rest in
 taskBox s=None /\ nextToken refs prior s=take 5 (TextRun [91]) /\
 skipn 5 s=c::93::rest.
Proof. repeat split;reflexivity. Qed.

Theorem ordinal_exact digits mark rest :
 ordinal digits mark (isEmpty rest) (peek rest)=true <->
 0<digits /\ digits<=9 /\ (mark=46 \/ mark=41) /\
 (rest=[] \/ exists c t,rest=c::t /\ horizontal c=true).
Proof.
 unfold ordinal. rewrite gap_exact. split.
 - intro H. apply andb_iff in H. destruct H as [D R].
   apply andb_iff in D. destruct D as [B M].
   apply andb_iff in B. destruct B as [P N]. apply le_bool in P,N.
   split;[exact P|]. split;[exact N|]. split.
   + destruct (Nat.eqb mark 46) eqn:E.
     * left. now apply eqb_true.
     * right. now apply eqb_true.
   + destruct rest as [|c t];[now left|]. right. exists c,t. now split.
 - intros [P [N [M R]]]. apply le_bool in P,N. unfold Nat.ltb. rewrite P,N.
   destruct M as [M|M];subst;destruct R as [R|[c [t [R H]]]];subst;try reflexivity;exact H.
Qed.

Theorem ordered_literal refs prior digits m rest :
 ordinal digits m (isEmpty rest) (peek rest)=true ->
 let s:=spell true m++rest in
 nextToken refs prior s=take 2 (TextRun [m]) /\
 markLength s=0 /\ skipn 2 s=rest.
Proof.
 intro H. apply ordinal_exact in H. destruct H as [_ [_ [[M|M] _]]];subst;repeat split;reflexivity.
Qed.
Theorem underline_literal refs prior m uniform rest :
 underline m uniform=true ->
 let s:=spell true m++rest in
 nextToken refs prior s=take 2 (TextRun [m]) /\ skipn 2 s=rest /\
 underline (peek s) true=false.
Proof.
 unfold underline. intro H. apply andb_iff in H. destruct H as [_ H].
 destruct (Nat.eqb m 45) eqn:E.
 - apply eqb_true in E. subst. repeat split;reflexivity.
 - cbn [orb] in H. apply eqb_true in H. subst. repeat split;reflexivity.
Qed.

Theorem closing_literal refs prior heading previous rest :
 closingHashes heading (isEmpty previous) (peek previous)=true <->
 heading=true /\ (orb (isEmpty previous) (headIs horizontal previous))=true /\
 nextToken refs prior (spell true 35++rest)=take 2 (TextRun [35]) /\
 skipn 2 (spell true 35++rest)=rest.
Proof.
 unfold closingHashes. rewrite gap_exact. split.
 - intro H. apply andb_iff in H. destruct H. repeat split;auto.
 - intros [H [B _]]. now rewrite H,B.
Qed.
Print Assumptions checkbox_exact.
Print Assumptions protect_task.
Print Assumptions ordered_literal.
Print Assumptions underline_literal.
Print Assumptions closing_literal.

(* Check the entire numeral, not just the two-byte escape at its end. *)
Fixpoint decimalRun (xs:Text) :=
 match xs with []=>True | d::tail=>digit d=true /\ decimalRun tail end.
Lemma read_digits ds tail fuel :
 decimalRun ds -> length ds<=fuel ->
 decimalHead fuel (ds++92::tail)=length ds.
Proof.
 revert fuel. induction ds as [|d ds IH];intros [|n] H B;try reflexivity;try solve [inversion B].
 destruct H as [D R]. cbn [app decimalHead length]. unfold digit,SourceLex.between in D.
 rewrite D. f_equal. apply IH;[exact R|now apply le_S_n].
Qed.
Theorem no_ordinal ds m rest :
 decimalRun ds -> ordinal (length ds) m (isEmpty rest) (peek rest)=true ->
 markLength (ds++spell true m++rest)=0.
Proof.
 intros D H. apply ordinal_exact in H. destruct H as [P [N [M _]]].
 assert (E:spell true m=92::[m]) by (destruct M;subst;reflexivity).
 rewrite E. change (markLength (ds++92::m::rest)=0).
 pose proof (read_digits ds (m::rest) 9 D N) as L.
 assert (A:forall d t,digit d=true ->
    markLength (d::t)=(let n:=decimalHead 9 (d::t) in
      if Nat.eqb n 0 then 0 else match skipn n (d::t) with 46::_ | 41::_=>S n | _=>0 end)).
 { intros d t B. do 46 (destruct d as [|d];[discriminate|]). reflexivity. }
 destruct ds as [|d ds];[inversion P|].
 cbn [app] in L |- *. rewrite (A d _ (proj1 D)). rewrite L. change (match skipn (length (d::ds)) ((d::ds)++92::m::rest)
   with 46::_ | 41::_=>S (length (d::ds)) | _=>0 end=0).
 now rewrite drop_prefix.
Qed.

Require ImageTarget.
Lemma trimmed_escape rest : exists t,trim (92::rest)=92::t.
Proof.
 unfold trim. change (exists t,reverseText (leftTrim (backwards rest [92]))=92::t).
 rewrite ImageTarget.back_acc. generalize (reverseText rest). intro xs.
 induction xs as [|x xs IH];[exists [];reflexivity|].
 change (exists t,reverseText (if white x then leftTrim (xs++[92]) else (x::xs)++[92])=92::t).
 destruct (white x);[exact IH|]. rewrite ImageTarget.back_join.
 exists (reverseText (x::xs)). reflexivity.
Qed.
Theorem no_underline m uniform rest :
 underline m uniform=true ->
 let s:=spell true m++rest in setext s=0 /\ thematic s=false.
Proof.
 intro H.
 unfold underline in H. apply andb_iff in H. destruct H as [_ H].
 assert (E:spell true m=92::[m]).
 { destruct (Nat.eqb m 45) eqn:M.
   - apply eqb_true in M. subst. reflexivity.
   - cbn [orb] in H. apply eqb_true in H. subst. reflexivity. }
 rewrite E. change (setext (92::m::rest)=0 /\ thematic (92::m::rest)=false).
 destruct (trimmed_escape (m::rest)) as [t T]. unfold setext,thematic. rewrite T.
 split;[destruct (any _ t)|];reflexivity.
Qed.
Print Assumptions no_ordinal.
Print Assumptions no_underline.
