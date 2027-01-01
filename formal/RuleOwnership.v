(* A rank is assigned only after both native blocks and physical rows
   have been collected in the same silent interval. Eligibility alone
   never decides between a Setext underline and a ruler. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rank Balance Damage Restriction StringEditor
 NativeEdit BreakProgram BreakOwnership RuleProgram RuleOwnerProgram.
Require Bridge DelimiterCuts NativeRank.
Set Implicit Arguments.

Inductive Spelling : nat -> nat -> Text -> Prop :=
 | End m n : 3<=n -> Spelling m n []
 | Skip c t m n : (c=32 \/ c=9 \/ (m=0 /\ c=62)) ->
                  Spelling m n t -> Spelling m n (c::t)
 | Ink c t m n : (c=45 \/ c=42 \/ c=95) -> (m=0 \/ m=c) ->
                 Spelling c (S n) t -> Spelling m n (c::t).
Lemma eq n m : Nat.eqb n m=true <-> n=m.
Proof. split;[apply eqb_true|intros ->;apply self_equal]. Qed.
Lemma alt a b : orb a b=true <-> a=true \/ b=true.
Proof. destruct a,b;intuition discriminate. Qed.
Lemma pad m c : padding c (Nat.eqb m 0)=true <-> c=32 \/ c=9 \/ (m=0 /\ c=62).
Proof.
 unfold padding. split.
 - intro H. apply alt in H as [A|B].
   + apply alt in A as [A|A];apply eqb_true in A;auto.
   + apply andb_iff in B as [M C]. apply eqb_true in M,C. auto.
 - intros [->|[->|[-> ->]]];reflexivity.
Qed.
Lemma marks c : mark c=true <-> c=45 \/ c=42 \/ c=95.
Proof.
 unfold mark. split.
 - intro H. apply alt in H as [H|H];[apply alt in H as [H|H]|];apply eqb_true in H;auto.
 - intros [->|[->| ->]];reflexivity.
Qed.
Theorem spelling_exact m n s :
 recognize m n s=true <-> Spelling m n s.
Proof.
 split.
 - revert m n. induction s as [|c t IH];intros m n H.
   + constructor. now apply le_bool.
   + cbn [recognize] in H. destruct (padding _ _) eqn:P.
     * apply Skip;[now apply pad|now apply IH].
     * destruct (andb _ _) eqn:A;[|discriminate].
       apply andb_iff in A as [U M]. apply Ink;[now apply marks| |now apply IH].
       apply alt in M as [F|F];apply eqb_true in F;auto.
 - intro H. induction H as [m n N|c t m n P _ IH|c t m n K E _ IH].
   + apply le_bool. exact N.
   + cbn [recognize]. rewrite (proj2 (pad m c) P). exact IH.
   + cbn [recognize]. assert (Z:padding c (Nat.eqb m 0)=false)
       by (destruct K as [->|[->| ->]];now destruct (Nat.eqb m 0)).
     assert (M:orb (Nat.eqb m 0) (Nat.eqb m c)=true)
       by (apply alt;destruct E;[left|right];now apply eq).
     rewrite Z,M,(proj2 (marks c) K). exact IH.
Qed.

(* Ranks are strictly increasing and belong only to real root blocks. *)
Inductive Sites (block:nat->Fact) : nat -> Text -> list nat -> Prop :=
 | Finish p : Sites block p [] []
 | Limit p c t : c<>LF -> Sites block p (c::t) []
 | Include p t ps :
    pos (block p)=p -> width (block p)=1 -> ruler (block p)=true -> grid (block p)=false ->
    Sites block (S p) t ps -> Sites block p (LF::t) (p::ps)
 | Omit p t ps :
    ~(pos (block p)=p /\ width (block p)=1 /\ ruler (block p)=true /\ grid (block p)=false) ->
    Sites block (S p) t ps -> Sites block p (LF::t) ps.
Lemma eligible b p :
 andb (andb (andb (Nat.eqb (pos b) p) (Nat.eqb (width b) 1)) (ruler b)) (negb (grid b))=true <->
 pos b=p /\ width b=1 /\ ruler b=true /\ grid b=false.
Proof.
 split.
 - intro H. apply andb_iff in H as [H G]. apply andb_iff in H as [H R].
   apply andb_iff in H as [P W]. apply eqb_true in P,W. destruct (grid b);[discriminate|auto].
 - intros [A [B [C D]]]. rewrite A,B,C,D,self_equal. reflexivity.
Qed.
Theorem sites_exact block p body ps :
 points p body block=ps <-> Sites block p body ps.
Proof.
 split.
 - intros <-. revert p. induction body as [|c t IH];intro p;[constructor|].
   cbn [points]. destruct (Nat.eqb c LF) eqn:E.
   + apply eqb_true in E. subst c. destruct (andb _ _) eqn:A.
     * apply eligible in A as [P [W [R G]]]. apply Include;auto.
     * apply Omit;[intro H;apply eligible in H;congruence|apply IH].
   + apply Limit. intro H. subst. discriminate.
 - intro H. induction H as [|p c t N|p t ps P W R G _ IH|p t ps F _ IH].
   + reflexivity.
   + cbn [points]. destruct (Nat.eqb c LF) eqn:E;[apply eqb_true in E;contradiction|reflexivity].
   + cbn [points]. rewrite P,W,R,G,!self_equal,IH. reflexivity.
   + cbn [points]. rewrite self_equal. destruct (andb _ _) eqn:A;[apply eligible in A;contradiction|exact IH].
Qed.
Fixpoint strictly first ps :=
 match ps with []=>True|p::t=>first<=p /\ strictly (S p) t end.
Lemma increasing block p s ps : Sites block p s ps -> strictly p ps.
Proof.
 intro H. induction H;try exact I.
 - split;[apply le_n|assumption].
 - match goal with A:strictly (S _) ?xs|-_=>destruct xs;[exact I|] end.
   destruct IHSites as [L R]. split;[eapply trans;[apply le_S,le_n|exact L]|exact R].
Qed.
Lemma zip_at r p rs ps tail after base :
 length rs=length ps -> strictly base (ps++p::after) ->
 ruleAt p (zip (rs++r::tail) (ps++p::after))=Some r.
Proof.
 revert ps base. induction rs as [|x rs IH];intros [|q ps] base E B;try discriminate.
 - cbn [app zip ruleAt]. now rewrite self_equal.
 - destruct B as [_ B]. cbn [app zip ruleAt]. destruct (Nat.eqb p q) eqn:M.
   + apply eqb_true in M. subst q. exfalso.
     assert (F:forall t n,strictly n (t++p::after) -> n<=p).
     { induction t as [|a t K];intros n [L R];[exact L|].
       eapply trans;[exact L|]. eapply trans;[apply le_S,le_n|]. exact (K _ R). }
     exact (Bridge.no_cycle (F _ _ B)).
   + apply (IH ps (S q));[now injection E|exact B].
Qed.
Theorem binding_occurrence r p rs ps tail after base body block :
 length rs=length ps -> length tail=length after ->
 points base body block=ps++p::after ->
 ruleAt p (bind (rs++r::tail) (points base body block))=Some r.
Proof.
 intros E L P. rewrite P. unfold bind,aligned. rewrite !length_app. cbn [length].
 rewrite E,L,self_equal. assert (K:Nat.ltb 0 (length ps+S (length after))=true)
  by (rewrite <-plus_n_Sm;reflexivity).
 rewrite K. apply (zip_at _ _ _ _ _ _ base E). apply (increasing (proj1 (sites_exact _ _ _ _) P)).
Qed.
Theorem no_guess rs ps :
 length rs<>length ps -> bind rs ps=[].
Proof.
 intro H. unfold bind,aligned. destruct (Nat.eqb _ _) eqn:E;[apply eqb_true in E;contradiction|].
 now destruct (Nat.ltb _ _).
Qed.
Print Assumptions spelling_exact.
Print Assumptions binding_occurrence.
Print Assumptions no_guess.
