(* One input gap may split a paragraph. Its right bound is still
   determined in the OLD index. No newly inserted break is an anchor. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Native NativeEdit Operations Selection Restriction
 Rendering StringEditor Rank Balance Damage ReceiptProgram ReceiptSelection
 AuthoringProgram BlockWriteProgram.

Inductive reaches (q:nat) : BlockView -> list BlockView -> BlockView -> Prop :=
| atEnd b rest : q<=blockEnd b -> reaches q b rest b
| advance b nxt rest result :
    blockEnd b<q -> validRow nxt=true -> blockStart nxt<=q -> isBody nxt=true ->
    reaches q nxt rest result -> reaches q b (nxt::rest) result.
Lemma next_iff q nxt :
 nextInvalid q nxt=false <-> validRow nxt=true /\ blockStart nxt<=q /\ isBody nxt=true.
Proof.
 unfold nextInvalid. split.
 - intro N. apply split_or in N as [N B]. apply split_or in N as [V P].
   apply double_neg in B,V. apply less_true,le_bool in P. auto.
 - intros [V [P B]]. apply le_bool,less_false in P. now rewrite V,P,B.
Qed.
Theorem split_scan q first rest last :
 scanSplit q first rest=Some last <-> reaches q first rest last.
Proof.
 split.
 - revert first. induction rest as [|nxt rest IH];intro b;cbn [scanSplit].
   + destruct (Nat.ltb _ _) eqn:T;[discriminate|].
     intro H. injection H as H. subst. apply atEnd,le_bool,less_true,T.
   + destruct (Nat.ltb _ _) eqn:T.
     * destruct (nextInvalid _ _) eqn:N;[discriminate|]. intro H.
       apply next_iff in N as [A [B C]]. apply le_bool in T. apply advance;auto.
     * intro H. injection H as H. subst. apply atEnd,le_bool,less_true,T.
 - intro R. induction R as [b rest H|b nxt rest last T A B C R IH];cbn [scanSplit].
   + apply le_bool,less_false in H. destruct rest;cbn [scanSplit];now rewrite H.
   + assert (N:nextInvalid q nxt=false) by (apply next_iff;auto).
     assert (E:Nat.ltb (blockEnd b) q=true) by (apply le_bool,T). now rewrite E,N.
Qed.
Theorem split_limit q first rest last :
 scanSplit q first rest=Some last -> q<=blockEnd last /\
 (last=first \/ (blockStart last<=q /\ isBody last=true /\ validRow last=true)).
Proof.
 intro H. apply split_scan in H. induction H;[auto|].
 destruct IHreaches as [L [->|T]];auto.
Qed.

Theorem split_grant v line b q o :
 inCode b=false -> resolveRow v line b q=Some o ->
 exists last,
    reaches q b (successors v (blockStart b)) last /\
    newStart o=blockStart b /\ newEnd o=blockEnd last /\
    (blockStart b<>blockStart last ->
       fenced line=false /\ extent o=rawLine line /\
       oldStart o=bodyStart line /\ oldEnd o=bodyEnd line).
Proof.
 intro Plain. unfold resolveRow,rowBounds. rewrite Plain.
 destruct (orb _ _);[discriminate|].
 destruct (scanSplit _ _ _) as [last|] eqn:Scan;[|discriminate].
 destruct (orb _ _) eqn:OK;[discriminate|].
 cbv zeta.
 destruct (match blockStart b with 0=>Some 0|S k=>option_map S (originalAt (retained v) k) end)
    as [a|];[|discriminate].
 destruct (if Nat.eqb (blockEnd last) (length (visible v)) then Some (length (baseline v))
           else originalAt (retained v) (blockEnd last)) as [z|];[|discriminate].
 destruct (orb (Nat.ltb z a) (Nat.ltb (length (baseline v)) z));[discriminate|].
 destruct (readSourceRange _ _ _ _) as [raw|] eqn:R;[|discriminate].
 cbn [option_map]. intro H. injection H as H. subst o.
 exists last. split;[apply split_scan,Scan|]. split;[reflexivity|]. split;[reflexivity|].
 intro Different.
 apply split_or in OK as [_ NotFence].
 destruct (Nat.eqb (blockStart b) (blockStart last)) eqn:E.
 { apply eqb_true in E. contradiction. }
 change (fenced line=false) in NotFence.
 unfold readSourceRange in R. rewrite NotFence in R.
 destruct (orb (negb (Nat.eqb (bodyStart line) a)) (negb (Nat.eqb (bodyEnd line) z))) eqn:Keep;[discriminate|].
 injection R as R. apply split_or in Keep as [Left Right].
 apply double_neg,eqb_true in Left,Right. cbn [oldStart oldEnd extent].
 repeat split;congruence.
Qed.

(* The old separator can end exactly at an invisible definition. Keep
   the definition to the right and add separators only on the new side. *)
Theorem hidden_cut distance left payload ordinary grant :
 beforeHidden distance left payload ordinary=Some grant <->
 left<=distance /\ (payload=false \/ ordinary=false) /\ grant=(distance,2).
Proof.
 unfold beforeHidden. destruct (Nat.ltb distance left) eqn:L.
 - split;[discriminate|intros [A _];apply le_bool,less_false in A;congruence].
 - apply less_true,le_bool in L. destruct payload,ordinary;cbn;intuition congruence.
Qed.
Theorem insert_before_hidden (prefix hidden value:Text) left payload ordinary grant :
 beforeHidden (length prefix) left payload ordinary=Some grant ->
 splice (prefix++hidden) (fst grant) 0 value=prefix++value++hidden.
Proof.
 intro H. apply hidden_cut in H as [_ [_ ->]]. apply empty_owner.
Qed.
Theorem final_blank (prefix value:Text) terminal complete units breaks a z :
 replaceTerminal terminal complete units breaks (length (prefix++[LF]))=Some (a,z) ->
 terminal=true /\ complete=true /\ breaks<units /\
 a=length prefix /\ z=S (length prefix) /\
 splice (prefix++[LF]) a (z-a) value=prefix++value.
Proof.
 unfold replaceTerminal. destruct terminal,complete;try discriminate.
 destruct (Nat.leb units breaks) eqn:U;[discriminate|].
 apply lt_complement in U. rewrite length_app. cbn [length].
 replace (length prefix+1-1) with (length prefix) by (rewrite comm,sub_plus;reflexivity).
 intro H. injection H as A Z. subst a z.
 rewrite sub_plus,<-plus_n_Sm,<-plus_n_O.
 repeat split;try assumption.
 pose proof (write_exact prefix [LF] [] value) as K.
 cbn [length app] in K. assert (nilapp:forall xs:Text,xs++[]=xs) by (induction xs;cbn;congruence). rewrite nilapp in K. exact K.
Qed.
Theorem spent_scope : spentAfter true=false /\ spentAfter false=true.
Proof. split;reflexivity. Qed.
Print Assumptions split_scan.
Print Assumptions split_grant.
Print Assumptions insert_before_hidden.
Print Assumptions final_blank.
