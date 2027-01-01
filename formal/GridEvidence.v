(* A size or a cache ticket is insufficient evidence of a live grid.
   Take the ranges left by Qt after composition delivery as untrusted. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering NativeEdit StringEditor Rank Balance
 Bridge Selection Damage Restriction PreeditPosition PreeditObject GridRepairProgram.
Require PageSplice RuleOwnership Adjacent FenceLookup.
Fixpoint assigned x spans:Prop:=match spans with
 | []=>False | h::t=>
 (composing h=false /\ resolved h=true /\ first h<=x /\ x<first h+width h) \/assigned x t end.
Definition permanent pre x :=
 match pre with None=>True | Some (a,k)=>x<a \/ a+k<=x end.
Lemma past_gap pre n x:permanent pre x -> x<skipGap pre n -> x<n.
Proof.
 destruct pre as [[a k]|];[|auto]. cbn [skipGap permanent].
 destruct (Nat.leb a n) eqn:E;[|auto]. apply le_bool in E.
 intros [L|L] U;[exact (trans L E)|].
 destruct (Adjacent.before_or_at x n) as [D|D];[assumption|].
 exfalso. exact (no_cycle (trans U (max_up D L))).
Qed.
Theorem actual spans pre x :permanent pre x ->
 forall n end_,coverage pre spans n=Some end_ ->x<end_ ->
 x<n \/ assigned x spans.
Proof.
 intros P. induction spans as [|h t IH];intros n z H Z.
 - injection H as <-. auto.
 - cbn [coverage] in H.
   destruct (orb _ _) eqn:B.
   + destruct (IH _ _ H Z) as [N|R];[now left|right;now right].
   + destruct (Nat.leb _ _) eqn:A;[|discriminate]. apply le_bool in A.
     destruct (IH _ _ H Z) as [N|R];[|right;now right].
     destruct (Adjacent.before_or_at x (skipGap pre n)) as [M|M].
     * left. exact (past_gap pre n x P M).
     * right. left. destruct (composing h),(resolved h);try discriminate.
       split;[reflexivity|]. split;[reflexivity|]. split;[exact (trans A M)|].
       destruct (Adjacent.before_or_at x (first h+width h)) as [L|L];[assumption|].
       exfalso. exact (no_cycle (trans N (max_up M L))).
Qed.
Lemma shown_range pre q size:q<size ->
 permanent pre (visible pre q true) /\ visible pre q true<visible pre size false.
Proof.
 intros L. destruct pre as [[a k]|];[|split;[exact I|exact L]].
 cbn [visible permanent]. destruct (Adjacent.before_or_at q a) as [B|B].
 - rewrite (less_false _ _ (proj1 (le_bool _ _) (PageSplice.weak B))).
   assert (E:Nat.eqb q a=false).
   { destruct (Nat.eqb _ _) eqn:E;[apply eqb_true in E;subst;exfalso;exact (no_cycle B)|reflexivity]. }
   rewrite E. destruct (Nat.ltb a size);cbn [orb andb];split;auto.
   exact (trans L (plus_left _ _)).
 - assert (U:a<size) by exact (trans (le_n_S _ _ B) L).
   assert (X:orb (Nat.ltb a q) (andb true (Nat.eqb q a))=true).
   { destruct (Adjacent.before_or_at a q) as [M|M].
     - unfold Nat.ltb. now rewrite (proj1 (le_bool _ _) M).
     - rewrite (both_way B M),self_equal. now destruct (Nat.ltb q q). }
   rewrite X. unfold Nat.ltb. rewrite (proj1 (le_bool _ _) U). cbn [orb].
   split;[right;now apply plus_both|].
   exact (plus_both L (le_n k)).
Qed.
Theorem certified_grid pre spans size:ready pre spans size=true ->
 forall i,i<size ->assigned (visible pre i true) spans.
Proof.
 unfold ready. destruct (Nat.eqb size 0) eqn:S.
 - apply eqb_true in S;subst. intros _ i L. inversion L.
 - destruct (coverage _ _ _) as [end_|] eqn:C;[|discriminate].
   intros B i L. apply le_bool in B.
   destruct (shown_range pre _ _ L) as [P X].
   destruct (actual _ _ _ P _ _ C (trans X B)) as [H|H];[inversion H|exact H].
Qed.
Print Assumptions certified_grid.

(* Qt can merge source formats through the IME interval. Keep IME-owned
   formatting, including a range strictly inside it. Any other range
   is split only where it meets that interval. *)
Definition covers p (e:nat*nat):=fst e<=p /\ p<snd e.
Fixpoint paints p ranges:Prop:=
 match ranges with []=>False|r::t=>covers p r \/paints p t end.
Lemma kept i z a b temp:
 keep i z a b temp=true <->temp=true \/ b<=i \/ z<=a \/ (i<=a /\ b<=z).
Proof.
 unfold keep. rewrite !RuleOwnership.alt,andb_iff,<-!le_bool. tauto.
Qed.
Lemma cut_parts p a b i z:
 paints p ((if Nat.ltb a i then [(a,i)] else [])++
           (if Nat.ltb z b then [(z,b)] else [])) <->
 ((a<=p /\ p<i) \/ (z<=p /\ p<b)).
Proof.
 assert (T:forall u v,Nat.ltb u v=false ->~(u<=p /\ p<v)).
 { intros u v E [L R]. apply less_true,le_bool in E. exact (no_cycle (trans R (trans E L))). }
 destruct (Nat.ltb a i) eqn:A,(Nat.ltb z b) eqn:B;
 cbn [app paints covers fst snd];try apply T in A;try apply T in B;unfold covers;cbn [fst snd];tauto.
Qed.
Theorem only_gap i z a b temp p:i<=z ->
 paints p (adjust i z a b temp) <->
 a<=p /\ p<b /\ (temp=true \/ (i<=a /\ b<=z) \/ p<i \/ z<=p).
Proof.
 intro IZ. unfold adjust. destruct (keep _ _ _ _ _) eqn:K.
 - apply kept in K. cbn [paints];unfold covers;cbn [fst snd]. split;[|tauto].
   intros [[L U]|H];[|contradiction]. split;[exact L|]. split;[exact U|].
   destruct K as [K|[K|[K|K]]];try tauto.
   + right;right;left;exact (trans U K).
   + right;right;right;exact (trans K L).
 - rewrite cut_parts.
   assert (D:~(temp=true \/ b<=i \/ z<=a \/ i<=a /\ b<=z)).
   { intro H. apply kept in H. congruence. }
   split.
   + intros [[A B]|[A B]].
     * assert (P:p<b).
       { destruct (Adjacent.before_or_at p b) as [Q|Q];[exact Q|].
         exfalso;apply D;right;left;exact (trans Q (PageSplice.weak B)). }
       tauto.
     * assert (P:a<=p).
       { destruct (Adjacent.before_or_at p a) as [Q|Q];[|exact Q].
         exfalso;apply D;right;right;left;exact (trans A (PageSplice.weak Q)). }
       tauto.
   + tauto.
Qed.
Theorem never_leaks a z s t p :
 a<=p -> p<z -> ~(a<=s /\ t<=z) ->
 ~paints p (adjust a z s t false).
Proof.
 intros L U D G. apply only_gap in G;[|exact (trans L (PageSplice.weak U))].
 destruct G as [_ [_ [E|[E|[E|E]]]]];[discriminate|contradiction| |].
 - exact (no_cycle (trans E L)).
 - exact (no_cycle (trans U E)).
Qed.
Print Assumptions only_gap.
Print Assumptions never_leaks.
