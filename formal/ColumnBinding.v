(* A diff can align either occurrence of a repeated word. Do not assume
   minimality, uniqueness or success of that diff. Derive the coordinates of
   each accepted band in both strings and the rank of its stable anchors. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations StringEditor NativeEdit Damage Selection Reload
  IndexedRows Pieces SourceLex ImageTarget Restriction ColumnKernel ColumnProgram.
Fixpoint occurrences c (s:Text) :=
 match s with []=>0 | x::xs=>if Nat.eqb c x then S (occurrences c xs) else occurrences c xs end.
Lemma occ_append c s t : occurrences c (s++t)=occurrences c s+occurrences c t.
Proof.
 induction s as [|x s IH];[reflexivity|]. cbn [app occurrences].
 destruct (Nat.eqb c x);now rewrite IH.
Qed.
Lemma absent c s : any (Nat.eqb c) s=false -> occurrences c s=0.
Proof.
 induction s as [|x s IH];[reflexivity|]. cbn [occurrences any].
 destruct (Nat.eqb c x);[discriminate|exact IH].
Qed.
Inductive belongs (g:Island) : list Island -> Prop :=
| here : forall tail, belongs g (g::tail)
| later : forall h tail, belongs g tail -> belongs g (h::tail).
Definition rankBefore old new x y c :=
 occurrences c (firstn x old)=occurrences c (firstn y new).
Lemma advance old new x y a b n k c :
 Nat.leb x a=true -> Nat.leb y b=true ->
 selected old x (a-x)=selected new y (b-y) ->
 any (Nat.eqb c) (selected old a n)=false ->
 any (Nat.eqb c) (selected new b k)=false ->
 rankBefore old new x y c -> rankBefore old new (a+n) (b+k) c.
Proof.
 unfold rankBefore. intros X Y E L R H.
 pose proof (concat_firstn old x (a-x)) as A. rewrite (split_order _ _ X) in A.
 pose proof (concat_firstn new y (b-y)) as B. rewrite (split_order _ _ Y) in B.
 rewrite !concat_firstn,A,B,!occ_append,E,H,(absent _ _ L),(absent _ _ R). reflexivity.
Qed.
Definition located old new g :=
 exists p q l r:Text, old=p++kept g++l /\ new=q++kept g++r /\
 length p=oldAt g /\ length q=newAt g /\ (final g=true -> l=[] /\ r=[]).
Lemma nil_end (s:Text): s++[]=s.
Proof. induction s;simpl;congruence. Qed.
Lemma position old new ds : forall x y groups g,
 Nat.leb x (length old)=true -> Nat.leb y (length new)=true ->
 verify old new ds x y=Some groups -> belongs g groups ->
 located old new g /\ forall c, touched groups c=false ->
 rankBefore old new x y c -> rankBefore old new (oldAt g) (newAt g) c.
Proof.
 induction ds as [|[[[[a b] n] k]|] ds IH];intros x y groups g X Y.
 - cbn [verify]. destruct (sameText _ _) as [E|];[|discriminate].
   intros V G. injection V as V. subst groups. inversion G;subst;[|match goal with H:belongs _ [] |- _ => inversion H end].
   split;[|now intros]. exists (firstn x old),(firstn y new),[],[].
   cbn [kept oldAt newAt final]. rewrite nil_end, (keep_length _ _ X),(keep_length _ _ Y).
   rewrite take_drop,E,take_drop. repeat split.
 - cbn [verify]. destruct (acceptsDelta _ _ _ _ _ _ _ _) eqn:D;[|discriminate].
   destruct (sameText _ _) as [E|];[|discriminate].
   destruct (verify _ _ _ _ _) as [more|] eqn:T;[|discriminate].
   intros V G. injection V as V. subst groups. unfold acceptsDelta in D.
   apply andb_iff in D as [L R]. apply andb_iff in L as [A B].
   apply andb_iff in R as [U _]. apply andb_iff in U as [O N].
   inversion G;subst.
   + split;[|now intros]. exists (firstn x old),(firstn y new),(skipn a old),(skipn b new).
     cbn [kept oldAt newAt final]. rewrite (keep_length _ _ X),(keep_length _ _ Y).
     pose proof (concat_skipn old x (a-x)) as P. rewrite (split_order _ _ A) in P.
     pose proof (concat_skipn new y (b-y)) as Q. rewrite (split_order _ _ B) in Q.
     rewrite <-P,take_drop,E,<-Q,take_drop. repeat split;try discriminate.
   + destruct (IH _ _ _ g O N T ltac:(assumption)) as [P Q]. split;[exact P|].
     intros c H F. apply Q. all:unfold touched in H;cbn [any deleted inserted] in H;
       destruct (any (Nat.eqb c) (selected old a n)) eqn:L;[discriminate|];
       destruct (any (Nat.eqb c) (selected new b k)) eqn:R;try discriminate.
     * exact H.
     * exact (advance old new x y a b n k c A B E L R F).
 - discriminate.
Qed.
Definition stableStart f (s:Text) := match s with []=>True | c::_=>f c=false end.
Lemma trimEvidence f s :
 (exists p, s=p++dropWhile f s) /\ stableStart f (dropWhile f s).
Proof.
 induction s as [|c s [[p P] H]];[split;[exists [];reflexivity|exact I]|].
 cbn [dropWhile]. destruct (f c) eqn:C.
 - split;[exists (c::p);cbn [app];now f_equal|exact H].
 - split;[exists [];reflexivity|exact C].
Qed.
Lemma bandEvidence groups g :
 exists p q, kept g=p++selectedBand groups g++q /\ length p=margin groups g /\ (final g=true -> q=[]) /\
 (oldAt g=0 /\ newAt g=0 \/ stableStart (touched groups) (selectedBand groups g)) /\
 (final g=true \/ stableStart (touched groups) (reverseText (selectedBand groups g))).
Proof.
 assert (L : exists p, kept g=p++leftTrimmed groups g /\
   (oldAt g=0 /\ newAt g=0 \/ stableStart (touched groups) (leftTrimmed groups g))).
 { unfold leftTrimmed. destruct (andb _ _) eqn:D.
   - apply andb_iff in D as [A B]. exists []. split;[reflexivity|].
     left;split;now apply eqb_true.
   - destruct (trimEvidence (touched groups) (kept g)) as [[p E] H]. exists p. auto. }
 destruct L as [p [P H]].
 assert (M:length p=margin groups g).
 { unfold margin. rewrite P,length_app,cancel_end. reflexivity. }
 exists p. unfold selectedBand. destruct (final g).
 - exists []. rewrite nil_end. repeat split;auto.
 - destruct (trimEvidence (touched groups) (reverseText (leftTrimmed groups g))) as [[q E] J].
   exists (reverseText q). rewrite back_twice.
   apply (f_equal reverseText) in E. rewrite back_twice,back_join in E.
   rewrite E in P,H. repeat split;try discriminate;auto.
   destruct H as [H|H];[auto|]. right. destruct (reverseText (dropWhile _ _));[exact I|exact H].
Qed.
Theorem anchored old new ds groups g :
 verify old new ds 0 0=Some groups -> belongs g groups ->
 exists p q l r:Text, old=p++selectedBand groups g++l /\
 new=q++selectedBand groups g++r /\
 (forall j,issue groups g j=(length p+j,length q+j)) /\
 (forall c, touched groups c=false -> occurrences c p=occurrences c q) /\
 (p=[] /\ q=[] \/ stableStart (touched groups) (selectedBand groups g)) /\
 (l=[] /\ r=[] \/ stableStart (touched groups) (reverseText (selectedBand groups g))).
Proof.
 intros V G. destruct (position old new ds 0 0 groups g eq_refl eq_refl V G)
 as [[a [b [d [e [X [Y [A [B F]]]]]]]] R].
 destruct (bandEvidence groups g) as [m [n [K [M [Z0 [L H]]]]]].
 exists (a++m),(b++m),(n++d),(n++e).
 split;[now rewrite X,K,!app_assoc|]. split;[now rewrite Y,K,!app_assoc|].
 split;[intro j;unfold issue;now rewrite !length_app,A,B,M,!assoc|].
 split.
 - intros c C. specialize (R c C eq_refl). unfold rankBefore in R.
   rewrite X,Y,<-A,<-B,!keep_prefix in R. now rewrite !occ_append,R.
 - split.
   + destruct L as [[U W]|L];[|auto]. left.
     rewrite U in A. rewrite W in B. destruct a,b;try discriminate.
     unfold margin,leftTrimmed in M. rewrite U,W in M. cbn [Nat.eqb andb] in M.
     assert (Z:length (kept g)-length (kept g)=0) by exact (cancel_end 0 _).
     rewrite Z in M. destruct m;[auto|discriminate].
   + destruct H as [H|H];[|auto]. left. destruct (F H) as [D E]. subst d e.
     now rewrite (Z0 H).
Qed.
Theorem issued_character a b object :
 transfer (Nat.eqb a b) object=true -> a=b /\ object=false.
Proof. unfold transfer. destruct object;destruct (Nat.eqb a b) eqn:E;try discriminate.
 intro. split;[now apply eqb_true|reflexivity]. Qed.
Theorem raw_break available body raw owned :
 physicalBreak available body raw owned=true ->
 available=true /\ body=10 /\ raw=10 /\ owned=true.
Proof.
 unfold physicalBreak. intros H. apply andb_iff in H as [H O].
 apply andb_iff in H as [H R]. apply andb_iff in H as [A B].
 apply eqb_true in R,B. auto.
Qed.
Print Assumptions anchored.
Print Assumptions raw_break.
