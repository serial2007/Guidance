(* End is exclusive for text, inclusive for the fold guard. A physical
   line feed immediately following an error row must never be folded. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Operations Rendering StringEditor Native NativeEdit Rank Balance
 Bridge Selection Damage Restriction Reload ScopeBoundaries SourceLex TokenProgram.
Require SeamReparse TokenProjection.
Require Import TokenProgram.
Inductive Ordered (size:nat):nat->list Range->Prop:=
 | endOfRows : forall prior,Ordered size prior []
 | rowAt : forall prior r rs, prior<=first r -> first r<past r -> past r<=size ->
     Ordered size (past r) rs -> Ordered size prior (r::rs).
Fixpoint covers rs p:Prop:=match rs with
 | []=>False |r::t=>(first r<=p /\ p<=past r) \/ covers t p end.
Lemma lower size low rs : Ordered size low rs -> forall p,covers rs p -> low<=p.
Proof.
 intro O. induction O;intros p C;[contradiction|].
 destruct C as [[L _]|C];[exact (trans H L)|].
 exact (trans H (trans (trans (le_S _ _ (le_n _)) H0) (IHO p C))).
Qed.
Lemma pass_exact size low rs : Ordered size low rs -> forall p,
 (exists k,Ordered size k (pass p rs)) /\
 (forall q,p<=q -> (covers rs q <-> covers (pass p rs) q)) /\
 (blocked p (pass p rs)=true <-> covers rs p).
Proof.
 intro O. induction O as [k|k r rs L B Z O IH];intro p.
 - split;[exists k;constructor|]. cbn [pass blocked covers]. intuition discriminate.
 - cbn [pass]. destruct (Nat.ltb (past r) p) eqn:E.
   + apply le_bool in E. destruct (IH p) as [T [M D]]. split;[exact T|].
     assert (N:forall q,p<=q -> ~q<=past r).
     { intros q A F. exact (no_cycle (trans E (trans A F))). }
     split;[intros q Q;specialize (N _ Q);rewrite <-(M _ Q);cbn [covers];tauto|].
     specialize (N p (le_n _)). rewrite D. cbn [covers]. tauto.
   + split;[exists k;constructor;assumption|]. split;[tauto|].
     apply less_true,le_bool in E. cbn [blocked covers]. split.
     * intro G. left. split;[apply le_bool,G|exact E].
     * intros [[A _]|C];apply le_bool;[exact A|].
       exact (trans (trans (le_S _ _ (le_n _)) B) (lower _ _ _ O _ C)).
Qed.
Inductive Breaks (s:Text):nat->list nat->Prop:=
 | done : forall n,Breaks s n []
 | line : forall n i points,n<=i -> i<length s -> get s i=LF ->
       Breaks s (S i) points -> Breaks s n (i::points).
Fixpoint includes (ps:list nat) i:Prop:=match ps with []=>False|p::t=>i=p \/ includes t i end.
Lemma put_space i:forall s,i<length s ->
 length (splice s i 1 [32])=length s /\
 forall q,get (splice s i 1 [32]) q=if Nat.eqb q i then 32 else get s q.
Proof.
 induction i as [|i IH];intros [|x s] H;try solve [inversion H].
 - split;[reflexivity|intros [|q];reflexivity].
 - destruct (IH s (le_S_n _ _ H)) as [A B].
   change (length (x::splice s i 1 [32])=S (length s) /\
        forall q,get (x::splice s i 1 [32]) q=if Nat.eqb q (S i) then 32 else get (x::s) q).
   split;[exact (f_equal S A)|]. intros [|q];[reflexivity|apply B].
Qed.

Lemma from_here s n ps :Breaks s n ps -> forall q,includes ps q -> n<=q.
Proof.
 intro H. induction H;intros q M;[contradiction|].
 destruct M as [->|M];[assumption|].
 eapply trans;[apply le_S,H|exact (IHBreaks q M)].
Qed.
Lemma same_tail s n ps :Breaks s n ps -> forall t,length t=length s ->
 (forall j,n<=j -> get t j=get s j) -> Breaks t n ps.
Proof.
 intro H. induction H;intros t E G;constructor;try assumption.
 - now rewrite E.
 - now rewrite G by assumption.
 - apply IHBreaks;[exact E|]. intros j L. apply G. eapply trans;[apply le_S,H|exact L].
Qed.
Lemma changed rs p s :p<length s ->
 let t:=if blocked p rs then s else splice s p 1 [32] in
 length t=length s /\ (forall q,q<>p -> get t q=get s q) /\ (blocked p rs=true -> t=s).
Proof.
 intro P. cbn zeta. destruct (blocked p rs);[auto|].
 destruct (put_space p s P) as [L G]. split;[exact L|]. split;[|discriminate].
 intros q N. rewrite G. destruct (Nat.eqb q p) eqn:E;[apply eqb_true in E;contradiction|reflexivity].
Qed.
Theorem folded s n ps : Breaks s n ps -> forall rs low,Ordered (length s) low rs ->
 length (foldTags rs ps s)=length s /\
 forall q, (covers rs q \/ ~includes ps q) -> get (foldTags rs ps s) q=get s q.
Proof.
 revert s n. induction ps as [|p ps IH];intros s n H rs low O;[auto|].
 inversion H as [|? ? ? N P LF_ More];subst.
 destruct (pass_exact _ _ _ O p) as [[k OK] [Same D]].
 pose proof (changed (pass p rs) p s P) as [L [F Equal]].
 set (t:=if blocked p (pass p rs) then s else splice s p 1 [32]) in *.
 assert (B:Breaks t (S p) ps).
 { apply (same_tail _ _ _ More t L). intros j J. apply F. intros ->. exact (no_cycle J). }
 cbn [foldTags]. fold t. rewrite <-L in OK.
 destruct (IH t (S p) B _ _ OK) as [len G].
 split;[now rewrite len|]. intros q X. rewrite G.
 - destruct (Nat.eqb q p) eqn:E.
   + apply eqb_true in E. subst q. replace t with s by (symmetry;apply Equal,D;cbn [includes] in X;tauto);reflexivity.
   + apply F. intros ->. now rewrite self_equal in E.
 - destruct X as [X|X];[|right;intro M;apply X;right;exact M].
   destruct (Nat.leb p q) eqn:E.
   + left. apply (Same _ (proj2 (le_bool _ _) E)). exact X.
   + right. intro M. pose proof (from_here _ _ _ More q M) as V.
     assert (T:p<=q) by exact (trans (le_S _ _ (le_n _)) V). apply le_bool in T. congruence.
Qed.

Lemma exact_units a b :length a=length b ->
 (forall p,p<length a ->get a p=get b p) -> a=b.
Proof.
 revert b. induction a as [|x a IH];intros [|y b] L G;try discriminate;[reflexivity|].
 assert (K:x=y) by exact (G 0 (le_n_S _ _ (le_0_n _))). subst y. f_equal.
 apply IH;[now injection L|]. intros p P. apply (G (S p)),le_n_S,P.
Qed.
Lemma skip_sum_get s i p:get s (i+p)=get (skipn i s) p.
Proof. revert s. induction i;intros [|x s];try reflexivity;[destruct p;reflexivity|apply IHi]. Qed.
Lemma slice_get s i n p :p<n -> get (selected s i n) p=get s (i+p).
Proof.
 intro L. unfold selected. rewrite skip_sum_get.
 generalize (skipn i s). intro cells. revert cells p L.
 induction n;intros [|x cells] [|p] L;try reflexivity;try solve [inversion L].
 exact (IHn cells p (le_S_n _ _ L)).
Qed.

Lemma row_size s r : first r<=past r -> past r<=length s ->
 length (rawRow s r)=past r-first r.
Proof.
 intros L R. unfold rawRow,selected. apply keep_length.
 rewrite (consumed _ _ (proj1 (le_bool _ _) (trans L R))). apply sub_le,le_bool,R.
Qed.
Lemma row_copy s i n : i+n<=length s ->
 s=firstn i s++selected s i n++skipn (i+n) s.
Proof.
 intro L. rewrite <-(concat_skipn s i n). symmetry. apply take_drop.
Qed.
Lemma unchanged_rows rs size x:Ordered size x rs ->
 forall s t,length s=size -> length t=size ->
 (forall q,covers rs q -> get s q=get t q) ->
 map (rawRow s) rs=map (rawRow t) rs.
Proof.
 intro O. induction O as [|x r rs X L R O IH];intros s t S T G;[reflexivity|].
 cbn [map]. f_equal;[|apply IH;auto;intros;apply G;right;assumption].
 assert (A:first r<=past r) by exact (trans (le_S _ _ (le_n _)) L).
 apply exact_units.
 - rewrite !row_size;try congruence;try assumption;now rewrite ?S,?T.
 - intros p P. rewrite row_size in P by (try assumption;now rewrite S).
   unfold rawRow. rewrite !slice_get by assumption. apply G. left. split;[apply plus_left|].
   pose proof (plus_both (le_n (first r)) (trans (le_S _ _ (le_n _)) P)) as B.
   now rewrite (split_order _ _ (proj1 (le_bool _ _) A)) in B.
Qed.
Definition bodies rows:=map (fun item:Text*bool*bool*nat =>fst (fst (fst item))) rows.
Lemma remembered rs s:bodies (savedRows s rs)=map (rawRow s) rs.
Proof. induction rs;[reflexivity|]. unfold bodies,savedRows in *. cbn [map remember fst]. now rewrite IHrs. Qed.
Theorem repair_intervals read s n ps rs base slots :
 Breaks s n ps -> Ordered (length s) 0 rs ->
 let foldedText:=foldTags rs ps s in
 let token:=TokenProjection.key base slots foldedText in
 let issued:=mask token foldedText 0 rs in
 length foldedText=length s /\
 bodies (savedRows foldedText rs)=map (rawRow s) rs /\
 (forall p,covers rs p -> get foldedText p=get s p) /\
 SeamReparse.Reparsed read issued.
Proof.
 intros B O text token issued. destruct (folded _ _ _ B _ _ O) as [L Same].
 split;[exact L|]. split.
 - rewrite remembered. apply (unchanged_rows _ _ _ O);[exact L|reflexivity|].
   intros q C. now apply Same;left.
 - split;[intros;apply Same;auto|apply SeamReparse.rebuilt].
Qed.

(* The raw region before each marker is read from the same source as
   its saved row. Neither the generated pipes nor LF can match a private
   unit. Prove the result for every cell prefix length. *)
Require TokenIsolation FenceLexer.
Lemma prefix_tally c k s: tally c (firstn k s)<=tally c s.
Proof.
 pose proof (TokenIsolation.tally_join c (firstn k s) (skipn k s)) as H.
 rewrite take_drop in H. rewrite H. apply plus_left.
Qed.
Lemma wing_tally s copied r c :
 124<c -> copied<=first r -> first r<=past r ->
 tally c (wing s copied r)<=tally c s.
Proof.
 intros C L R. unfold wing. rewrite !TokenIsolation.tally_join.
 assert (B:Nat.eqb c 124=false) by (apply TokenIsolation.different;exact C).
 assert (A:Nat.eqb c 10=false) by (apply TokenIsolation.different;exact (trans (a:=11) (b:=125) (c:=c) (proj2 (le_bool 11 125) eq_refl) C)).
 assert (NoBreak:forall enabled:bool,tally c (if enabled then [10] else [])=0).
 { intros [];[unfold tally;cbn [countIf];now rewrite A|reflexivity]. }
 rewrite NoBreak. cbn [Nat.add].
 assert (Q:tally c (selected s copied (first r-copied))+tally c (skipn (first r) s)<=tally c s).
 { pose proof (TokenIsolation.tally_join c (firstn copied s) (skipn copied s)) as H.
   rewrite take_drop in H. rewrite H. rewrite (concat_skipn s copied (first r-copied)),
     (split_order _ _ (proj1 (le_bool _ _) L)),TokenIsolation.tally_join.
   rewrite (comm (tally c (firstn copied s))). apply plus_left. }
 eapply trans;[|exact Q]. apply plus_both;[constructor|].
 destruct (rowColumns r);[apply le_0_n|].
 rewrite TokenIsolation.tally_join. assert (U:tally c [124]=0) by
     (unfold tally;cbn [countIf];now rewrite B).
 rewrite U,<-plus_n_O. unfold rawRow,selected. eapply trans;[apply prefix_tally|apply prefix_tally].
Qed.
Theorem marker_location s copied r base slots tail:
 124<base -> copied<=first r -> first r<=past r ->
 let key:=TokenProjection.key base slots s in
 findText key (mask key s copied (r::tail))=Some (length (wing s copied r)).
Proof.
 intros C L R key. cbn [mask]. unfold key,TokenProjection.key,reserve. cbn zeta.
 destruct (andb _ _) eqn:K.
 - apply andb_iff in K as [A _]. destruct (any _ _) eqn:E;[discriminate|].
   apply TokenIsolation.first_reserved.
   + rewrite <-plus_n_Sm. apply le_n_S,plus_left.
   + pose proof (wing_tally s copied r base C L R) as H. now rewrite (TokenIsolation.empty_count _ _ E) in H.
 - apply TokenIsolation.first_reserved;[apply TokenIsolation.chosen_end|].
   rewrite TokenIsolation.tally_join. eapply trans;[apply wing_tally;[|exact L|exact R]|apply plus_left].
   exact (trans C (plus_left _ _)).
Qed.
Print Assumptions folded.
Print Assumptions repair_intervals.
Print Assumptions marker_location.
