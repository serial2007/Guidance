(* The materialized list, not a set of possible openers. In particular
   a delimiter in a consumed TeX payload cannot acquire another owner. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Selection
 Restriction Rank Balance Bridge Reload ScopeBoundaries MathKernel MathProgram
 MathScope CellShieldProgram SearchState FormulaReceiptsProgram.
Require DelimiterCuts.

Fixpoint ordered lo hi (rs:list (nat*Receipt)):Prop:=
 match rs with
 | []=>lo<=hi
 | (p,r)::t=>lo<=p /\ 0<width r /\ ordered (p+width r) hi t end.

Lemma relax a b c xs:a<=b -> ordered b c xs -> ordered a c xs.
Proof.
 intros L H. destruct xs as [|[p r] t];[exact (trans L H)|].
 destruct H as [K T]. split;[exact (trans L K)|exact T].
Qed.
Lemma cat rs:forall a b c more,ordered a b rs -> ordered b c more ->
 ordered a c (rs++more).
Proof.
 induction rs as [|[p r] t IH];intros a b c more H K;[exact (relax _ _ _ _ H K)|].
 destruct H as [X [Y Z]]. split;[exact X|]. split;[exact Y|exact (IH _ _ _ _ Z K)].
Qed.
Lemma interval fuel :forall base raw s,
 ordered base (base+length s) (reference fuel base raw s).
Proof.
 induction fuel as [|n IH];intros base raw s;[apply plus_left|].
 destruct s as [|c t];[apply plus_left|].
 set (s:=c::t). pose proof (progress raw s ltac:(discriminate)) as [P B].
 cbn [reference]. fold s.
 set (k:=used s (issue raw s)) in *.
 specialize (IH (base+k) (skipn k raw) (skipn k s)).
 rewrite (consumed _ _ (proj1 (le_bool _ _) B)),<-assoc,
   (split_order _ _ (proj1 (le_bool _ _) B)) in IH.
 unfold k in *. destruct (issue raw s) as [r|].
 - split;[constructor|]. split;assumption.
 - exact (relax _ _ _ _ (plus_left _ _) IH).
Qed.
Fixpoint extent (ls:list Lane):nat:=
 match ls with []=>0|l::t=>length (syntaxData l)+extent t end.
Lemma uncached_order ls:forall p,ordered p (p+extent ls) (uncached ls p).
Proof.
 induction ls as [|l t IH];intro p;[apply plus_left|].
 cbn [uncached extent]. rewrite assoc.
 apply (cat _ _ (stopAt p l));[|apply IH].
 unfold events,stopAt. destruct (opaque l);[apply plus_left|apply interval].
Qed.
Theorem actual_order ls p state:Cold p state ->
 ordered p (p+extent ls) (actual ls state p).
Proof. intro C. rewrite many by assumption. apply uncached_order. Qed.

Lemma span_bound xs:forall a b,ordered a b xs -> a<=b.
Proof.
 induction xs as [|[p r] t IH];intros a b H;[exact H|].
 destruct H as [L [_ R]]. exact (trans L (trans (plus_left _ _) (IH _ _ R))).
Qed.
Lemma slot pre:forall lo hi p r post,
 ordered lo hi (pre++(p,r)::post) ->
 ordered lo p pre /\ 0<width r /\ p+width r<=hi /\ ordered (p+width r) hi post.
Proof.
 induction pre as [|[q s] pre IH];intros lo hi p r post H.
 - destruct H as [L [K R]]. exact (conj L (conj K (conj (span_bound _ _ _ R) R))).
 - destruct H as [L [K R]]. destruct (IH _ _ _ _ _ R) as [A B].
   exact (conj (conj L (conj K A)) B).
Qed.
Lemma member (xs:list (nat*Receipt)) p r: DelimiterCuts.In (p,r) xs -> exists a b,xs=a++(p,r)::b.
Proof.
 induction xs as [|x t IH];[contradiction|]. intros [->|H].
 - exists [],t. reflexivity.
 - destruct (IH H) as [a [b ->]]. exists (x::a),b. reflexivity.
Qed.
Lemma outside a b xs p r:ordered a b xs ->DelimiterCuts.In (p,r) xs ->
 a<=p /\ p<b.
Proof.
 intros H I. destruct (member _ _ _ I) as [pre [post E]]. rewrite E in H.
 destruct (slot _ _ _ _ _ _ H) as [A [B [C _]]].
 split;[exact (span_bound _ _ _ A)|].
 eapply trans;[|exact C]. replace (S p) with (p+1) by now rewrite <-plus_n_Sm,<-plus_n_O.
 exact (plus_both (le_n _) B).
Qed.
Theorem exclusive lo hi pre p r post q t :
 ordered lo hi (pre++(p,r)::post) ->
 DelimiterCuts.In (q,t) (pre++(p,r)::post) ->
 p<=q -> q<p+width r ->
 q=p /\ t=r /\ ~DelimiterCuts.In (q,t) pre /\ ~DelimiterCuts.In (q,t) post.
Proof.
 intros H I L R. destruct (slot _ _ _ _ _ _ H) as [A [_ [_ B]]].
 assert (X:~DelimiterCuts.In (q,t) pre).
 { intro D. exact (no_cycle (trans (proj2 (outside _ _ _ _ _ A D)) L)). }
 assert (Y:~DelimiterCuts.In (q,t) post).
 { intro D. exact (no_cycle (trans R (proj1 (outside _ _ _ _ _ B D)))). }
 assert (Z:DelimiterCuts.In (q,t) ((p,r)::post)).
 { clear -I X. induction pre as [|h pre IH];[assumption|].
   destruct I as [E|E];[exfalso;apply X;now left|apply IH;[assumption|intro D;apply X;now right]]. }
 destruct Z as [E|D];[injection E as -> ->;auto|contradiction].
Qed.
Print Assumptions actual_order.
Print Assumptions exclusive.
