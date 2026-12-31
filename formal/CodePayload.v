(* A physical code span has no LF and no adjacent backticks in its
   transmitted body. Its logical payload has no such restriction. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rank Balance Restriction SourceLex SourceMarkup
 InlineProgram ImageTarget LinkWireProgram AttributeCodec CodeSpanProgram.
Set Implicit Arguments.

Definition tick := Nat.eqb 96.
Definition begins := headIs tick.
Definition ends s := begins (reverseText s).
Definition hasInk := any (fun x=>negb (Nat.eqb x 32)).
Definition noBreak := any (Nat.eqb 10).
Definition ticks := any tick.

Lemma any_cat (f:nat->bool) a b : any f (a++b)=orb (any f a) (any f b).
Proof. induction a;[reflexivity|]. cbn [app any]. rewrite IHa. now destruct (f a). Qed.
Lemma any_rev (f:nat->bool) a : any f (reverseText a)=any f a.
Proof.
 induction a as [|c a IH];[reflexivity|].
 change (reverseText (c::a)) with (backwards a [c]).
 rewrite back_acc,any_cat,IH. cbn [any]. now destruct (f c),(any f a).
Qed.
Lemma rev_tail c a : a<>[] -> ends (c::a)=ends a.
Proof.
 intro H. unfold ends,begins. change (reverseText (c::a)) with (backwards a [c]).
 rewrite back_acc. pose proof (back_twice a) as B.
 destruct (reverseText a);[change ([]=a) in B;congruence|reflexivity].
Qed.
Lemma not_pair s : ticks s=false -> adjacentTicks s=false.
Proof.
 induction s as [|c s IH];[reflexivity|]. cbn [ticks any adjacentTicks].
 unfold tick. destruct (Nat.eqb 96 c) eqn:E;[discriminate|].
 assert (N:Nat.eqb c 96=false).
 { destruct (Nat.eqb c 96) eqn:D;[apply eqb_true in D;subst;discriminate|reflexivity]. }
 rewrite N. apply IH.
Qed.

Lemma protected_limits s : safeWire false s -> ticks s=false /\ noBreak s=false.
Proof.
 induction s as [|c t IH];[now split|].
 intros [[_ [_ [_ [L [_ [_ [T _]]]]]]] R]. destruct (IH R) as [A B].
 unfold ticks,noBreak in A,B |- *. cbn [any]. rewrite A,B.
 assert (sym:forall x, Nat.eqb c x=false -> Nat.eqb x c=false).
 { intros x H. destruct (Nat.eqb x c) eqn:E;[apply eqb_true in E;subst;
   rewrite MathScope.eq_refl_nat in H;discriminate|reflexivity]. }
 unfold tick. now rewrite (sym _ T),(sym _ L).
Qed.

Theorem body_exact more s :
 let body:=payload more s in
 body<>[] /\ adjacentTicks body=false /\ noBreak body=false /\ decodeInline body=s.
Proof.
 unfold payload. destruct (protectCode more s) eqn:P.
 - set (data:=attribute false false s).
   destruct (protected_limits _ (encoded_safe false false s)) as [T L]. fold data in T,L.
   split;[discriminate|]. split.
   + apply not_pair. unfold ticks in *. now rewrite !any_cat,T.
   + split.
     * unfold noBreak in *. now rewrite !any_cat,L.
     * unfold decodeInline.
       assert (K:stripStart codePrefix (codePrefix++data++[58])=Some (data++[58])) by reflexivity.
       rewrite K,back_join.
       change (headIs (Nat.eqb 58) (reverseText [58]++reverseText data)) with true.
       rewrite length_app,cancel_end,keep_prefix. apply attribute_round_trip.
 - unfold protectCode in P. apply no_or in P as [P _].
   apply no_or in P as [P L]. apply no_or in P as [P T]. apply no_or in P as [N C].
   split;[intro E;subst;discriminate|]. split;[assumption|]. split;[assumption|].
   unfold starts in C. unfold decodeInline. now destruct (stripStart _ _).
Qed.

Lemma tick_ink s : begins s=true -> hasInk s=true.
Proof.
 destruct s as [|x xs];[discriminate|].
 change (Nat.eqb 96 x=true -> hasInk (x::xs)=true). intro E. apply eqb_true in E. now subst.
Qed.
Lemma padding_ink s : padding s=true -> hasInk s=true.
Proof.
 unfold padding. intro H. apply AttributeNumber.split_or in H as [T|P].
 - apply AttributeNumber.split_or in T as [A|A];[now apply tick_ink|].
   apply tick_ink in A. unfold hasInk in *. now rewrite any_rev in A.
 - apply AttributeNumber.split_and in P. exact (proj2 P).
Qed.
Lemma unpad s : padding s=true -> padded (32::s++[32])=true.
Proof.
 intro H. apply padding_ink in H. unfold padded,edges.
 change (reverseText (32::s++[32])) with (reverseText ((32::s)++[32])).
 rewrite back_join. cbn [any]. unfold hasInk in H. now rewrite any_cat,H.
Qed.
Lemma no_return s : noBreak s=false ->
 map (fun x=>if Nat.eqb x LF then 32 else x) s=s.
Proof.
 induction s as [|c t IH];[reflexivity|].
 intro H. apply no_or in H as [L T]. cbn [map]. rewrite IH by exact T.
 unfold LF. destruct (Nat.eqb c 10) eqn:A;[apply eqb_true in A;subst;discriminate|reflexivity].
Qed.
Theorem recover_body more s :
 codeContent (insideCode (payload more s))=s.
Proof.
 destruct (body_exact more s) as [_ [_ [L D]]].
 set (v:=payload more s) in *. unfold insideCode,codeContent.
 destruct (padding v) eqn:P.
 - rewrite no_return;[|unfold noBreak in *;cbn [any];now rewrite any_cat,L].
   rewrite unpad by assumption. cbn [length skipn]. rewrite length_app.
   replace (S (length v+length [32])-2) with (length v)
     by (cbn [length];rewrite <-plus_n_Sm,<-plus_n_O;cbn;now destruct (length v)).
   now rewrite keep_prefix.
 - unfold padding in P. apply no_or in P as [_ B]. now rewrite no_return,B by assumption.
Qed.
Print Assumptions body_exact.
Print Assumptions recover_body.
