(* A whole run of empty rule paragraphs has a single physical grant.
   The surrounding LF run can contain other blocks and other rules.
   Positions in this proof are body ranks, never glyph identities. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Operations Rendering StringEditor Native NativeEdit Rank Balance
 Bridge Selection Damage Restriction Reload ScopeBoundaries BreakProgram BreakOwnership
 RuleProgram RuleOwnerProgram RuleOwnership RuleWrite RuleSeam RulePublication.
Require SeamReparse RuleHistory SourceBlocks HorizontalRule.

Inductive Group :=
 | lastRule (line:Text)
 | more (line:Text) (extraLF:nat) (remaining:Group).
Fixpoint legalRows xs:Prop:=match xs with
 | lastRule line=>candidate line=true
 | more line _ t=>candidate line=true /\ legalRows t end.
Fixpoint text xs:=match xs with
 | lastRule line=>line
 | more line n t=>line++breaks (S n)++text t end.
Fixpoint rows (l:Text) xs:=match xs with
 | lastRule line=>[boundRow l line]
 | more line n t=>boundRow l line::rows ((l++line)++breaks (S n)) t end.
Fixpoint count xs:=match xs with lastRule _=>1|more _ _ t=>S (count t) end.
Lemma count_exact xs:forall l,length (rows l xs)=count xs.
Proof. induction xs;intros l;[reflexivity|]. cbn [rows length count]. now rewrite IHxs. Qed.
Lemma admissible xs:legalRows xs -> clean (text xs) /\ text xs<>[].
Proof.
 induction xs as [line|line n t IH];[apply accepted_plain|]. intros [C K].
 destruct (accepted_plain _ C) as [A B]. destruct (IH K) as [V _].
 cbn [text]. split;[apply join_clean;[exact A|apply join_clean;[apply feeds_clean|exact V]]|].
 destruct line;[contradiction|discriminate].
Qed.
Fixpoint ranks p n:=match n with 0=>[]|S k=>p::ranks (S p) k end.
Lemma length_ranks n:forall p,length (ranks p n)=n.
Proof. induction n;intros p;[reflexivity|]. cbn [ranks length]. now rewrite IHn. Qed.
Fixpoint reported (block:nat->Fact) p n:Prop:=
 match n with 0=>True|S k=>let b:=block p in
 pos b=p /\ width b=1 /\ ruler b=true /\ grid b=false /\ reported block (S p) k end.
Lemma observed block n:forall p tail,reported block p n ->
 points p (breaks n++tail) block=ranks p n++points (p+n) tail block.
Proof.
 induction n;intros p tail H;[now rewrite <-plus_n_O|].
 destruct H as [P [W [A [B T]]]]. cbn [breaks app points ranks].
 rewrite P,W,A,B,!self_equal,<-plus_n_Sm. cbn [andb negb]. now rewrite IHn.
Qed.

Definition gap source prior l:=match prior with None=>True|Some k=>
 k<length (l:Text) /\ onlyLF (selected source k (length l-k))=true end.
Lemma next_gap x n suffix :
 gap (x++breaks (S n)++suffix) (Some (length x)) (x++breaks (S n)).
Proof.
 unfold gap. rewrite length_app,sub_plus. split.
 - rewrite break_length,<-plus_n_Sm. apply le_n_S,plus_left.
 - rewrite copy_exact. apply lf_only. now rewrite break_length.
Qed.
Lemma gather_all block base band tail after post :
 length tail=length after ->
 forall xs prior leading pos0 l ending previous,
 legalRows xs -> length prior=length leading ->
 points base band block=leading++ranks pos0 (count xs)++after ->
 let src:=l++text xs++ending in
 let bound:=bind (prior++rows l xs++tail) (points base band block) in
 gap src previous l ->
 Grant src bound pos0 (count xs) (breaks (count xs)++post) previous (rows l xs).
Proof.
 intro T. induction xs as [line|line n xs IH];intros prior firsts p l ending previous M L P src paired G.
 - cbn [count breaks rows app]. apply Take.
   + exact (binding_occurrence (boundRow l line) p prior firsts tail after base band block L T P).
   + destruct line;[discriminate|]. cbn [boundRow left right length]. rewrite <-plus_n_Sm. apply le_n_S,plus_left.
   + unfold src,boundRow. cbn [right text]. rewrite !length_app,assoc. apply plus_left.
   + exact G.
   + constructor.
 - destruct M as [K M]. cbn [count breaks rows app]. apply Take.
   + apply (@binding_occurrence (boundRow l line) p prior firsts
       (rows ((l++line)++breaks (S n)) xs++tail) (ranks (S p) (count xs)++after) base band block L).
     * now rewrite !length_app,count_exact,length_ranks,T.
     * exact P.
   + destruct line;[discriminate|]. cbn [boundRow left right length]. rewrite <-plus_n_Sm. apply le_n_S,plus_left.
   + unfold src,boundRow. cbn [right text]. rewrite !length_app,!assoc.
     eapply trans;[|apply plus_left]. eapply trans;apply plus_left.
   + exact G.
   + specialize (IH (prior++[boundRow l line]) (firsts++[p]) (S p) ((l++line)++breaks (S n))
        ending (Some (length (l++line))) M).
     rewrite !length_app,L,<-!app_assoc in IH.
     cbn [app] in IH. specialize (IH eq_refl P).
     unfold src,paired. cbn [text right boundRow rows]. rewrite <-!app_assoc.
     apply IH. rewrite <-length_app,!(app_assoc l line). apply next_gap.
Qed.

(* The storage guard checks both surviving ranks. A changed prefix in an
   earlier operation may shift the live point, so keep the ranks distinct. *)
Lemma boundaries p i n u v suffix :
 let from:=p+n in let oldSize:=p+(n+suffix) in let liveSize:=i+suffix in
 permits u v p from i liveSize oldSize=true <->
 (i=0 \/ u=p-1) /\ (if Nat.eqb suffix 0 then True else v=from).
Proof.
 intros from oldSize liveSize. unfold permits.
 assert (K:from<=oldSize) by (unfold from,oldSize;rewrite assoc;apply plus_left).
 assert (B:Nat.eqb i liveSize=Nat.eqb suffix 0).
 { unfold liveSize. induction i;[destruct suffix;reflexivity|exact IHi]. }
 rewrite (proj1 (le_bool _ _) K),B. cbn [andb].
 rewrite andb_iff,alt,eq,eq. destruct suffix.
 - cbn [Nat.eqb]. unfold from,oldSize. rewrite <-plus_n_O,self_equal. tauto.
 - cbn [Nat.eqb]. now rewrite eq.
Qed.
Lemma body_gate p xs:deletion (count xs) 0 p p false=true.
Proof. unfold deletion. rewrite !self_equal. destruct xs;reflexivity. Qed.
Lemma band_points block n:forall start suffix,
 points start (breaks n++suffix) block=
 points start (breaks n) block++points (start+n) suffix block.
Proof.
 induction n;intros start suffix;[now rewrite <-plus_n_O|].
 cbn [breaks app points]. rewrite <-plus_n_Sm,IHn.
 destruct (andb _ _);reflexivity.
Qed.

Lemma legal_run xs l a b r:
 legalRows xs ->
 let old:=breaks a++text xs++breaks b in
 let raw:=l++old++r in
 get raw (length l-1)<>13 ->
 forall v,legal raw 0 (Change l old v (Tail r)).
Proof.
 intros M old raw C v. destruct (admissible xs M) as [A B].
 assert (P:clean old) by
   (unfold old;apply join_clean;[apply feeds_clean|apply join_clean;[exact A|apply feeds_clean]]).
 assert (N:old<>[]).
 { unfold old. destruct a;[destruct (text xs);[contradiction|discriminate]|discriminate]. }
 split;[|exact (conj (@safe_right l old r P N) I)].
 unfold raw in *. destruct old as [|x t];[contradiction|].
 apply first_safe;[apply P;now left|now left].
Qed.

Theorem write_group read xs block base earlier body prior tail l a b r following kind blanks :
 let p:=base+earlier in let n:=count xs in
 let leftRanks:=points base (breaks earlier) block in
 let endRanks:=points (p+n) body block in
 let position:=l++breaks a in let old:=breaks a++text xs++breaks b in
 let source:=l++old++r in
 let all:=points base (breaks earlier++breaks n++body) block in
 let owners:=bind (prior++rows position xs++tail) all in
 let value:=replacement true following (lineFeeds kind blanks) a b in
 let out:=l++value++r in
 legalRows xs -> reported block p n ->
 length prior=length leftRanks -> length tail=length endRanks ->
 get source (length l-1)<>13 ->
 gather source owners p n (breaks n++body) None=Some (rows position xs) /\
 submitAll source 0 (Change l old value (Tail r)) (Some (0,[]))=Some out /\
 selected source (length l) (length old)=old /\
 splice out (length l) (length value) old=source /\
 (following=true ->oneLine l ->
   physical out=l::[]::physical (breaks (extra a+extra b)++r)) /\
 (following=false ->0<blanks ->reopenCount kind (length value)=blanks) /\
 SeamReparse.Reparsed read out /\ SeamReparse.Reparsed read source.
Proof.
 intros p n leftRanks endRanks position old source all owners value out M Q L T C.
 assert (E:all=leftRanks++ranks p n++endRanks).
 { unfold all. rewrite band_points. fold p. rewrite (observed block n p body Q). reflexivity. }
 split.
 - apply gather_exact. unfold owners,source,old,all. rewrite <-!app_assoc,(app_assoc l (breaks a)).
   apply (@gather_all block base (breaks earlier++breaks n++body) tail endRanks body T
     xs prior leftRanks p position (breaks b++r) None M L E). exact I.
 - pose proof (legal_run xs l a b r M C value) as K.
   destruct (written_exact l r (text xs) a b true following (lineFeeds kind blanks) K)
     as [A [B [D _]]]. split;[exact A|]. split;[exact B|]. split;[exact D|].
   split;[intro H;subst following;apply interior_gap|].
   split;[intro H;subst following;apply trailing|].
   split;apply SeamReparse.rebuilt.
Qed.
Print Assumptions gather_all.
Print Assumptions write_group.
