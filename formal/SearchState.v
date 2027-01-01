(* All four failedUntil buckets, across an arbitrary number of forward
   searches. The witness for a cached miss includes the exact source
   suffix, the last unit of the new opening and the old scan frontier. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Selection
 Restriction Rank Balance Bridge Reload ScopeBoundaries MathKernel MathProgram MathScope
 CellShieldProgram.
Require Outside ParserBytes.

Definition Safe base s (state:Cache) :=
 forall d m,state (bucket d m)<=base+length s /\
  forall pre t,s=pre++finalOpener d m::t ->
  base+S (length pre)<state (bucket d m) -> closeAt d m t=None.
Lemma cold base s state : (forall d m,state (bucket d m)<=base) -> Safe base s state.
Proof.
 intros B d m. specialize (B d m). split;[exact (trans B (plus_left _ _))|].
 intros pre t E L. exfalso. exact (no_cycle (trans L (trans B (plus_left _ _)))).
Qed.
Lemma advance base a t state :Safe base (a++t) state -> Safe (base+length a) t state.
Proof.
 intros G d m. destruct (G d m) as [B H]. split.
 - now rewrite length_app,assoc in B.
 - intros pre more E L. apply (H (a++pre)).
   + now rewrite E,app_assoc.
   + now rewrite length_app,plus_n_Sm,assoc.
Qed.
Lemma end_bound m t:failedEnd m t<=length t.
Proof. induction t;[apply le_n|]. cbn [length failedEnd]. destruct (stopsInline _ _);auto using le_n_S,le_0_n. Qed.
Lemma separate d m a b: Nat.eqb (bucket d m) (bucket a b)=true -> d=a /\ m=b.
Proof. destruct d,m,a,b;cbn;intuition discriminate. Qed.
Lemma miss base t state d m : Safe base t state -> closeAt d m t=None ->
 Safe base t (save state d m (base+failedEnd m t)).
Proof.
 intros G N i j. unfold save.
 destruct (Nat.eqb _ _) eqn:D;[apply separate in D as [-> ->]|apply G]. split.
 - apply plus_both;[apply le_n|apply end_bound].
 - intros pre tail E L. subst t. apply Outside.plus_cancel in L.
   apply no_partial_match. exact (@negative_cache_exact d m pre tail N L).
Qed.
Definition shifted p (k:option nat) := option_map (fun n=>p+n) k.
Theorem lookup base prefix d m tail state :
 let pos:=base+S (length prefix) in
 Safe base (prefix++finalOpener d m::tail) state ->
 let '(found,next):=search state d m pos tail in
 found=shifted pos (closeAt d m tail) /\ Safe pos tail next.
Proof.
 intros pos G. assert (N:Safe pos tail state).
 { pose proof (advance base (prefix++[finalOpener d m]) tail state) as H.
   rewrite <-app_assoc,length_app in H. cbn [app length] in H.
   rewrite <-plus_n_Sm,<-plus_n_O in H. now apply H. }
 unfold search. destruct (Nat.ltb _ _) eqn:C.
 - apply le_bool in C. rewrite (proj2 (G d m) prefix tail eq_refl C). split;[reflexivity|exact N].
 - destruct (closeAt _ _ _) eqn:E;split;try reflexivity;[exact N|apply miss;assumption].
Qed.
Definition opening d m :=match d,m with
 | true,false=>[] |true,true=>[36]|false,_=>[92] end.
Lemma open_shape prefix d m t :
 prefix++beginToken d m++t=(prefix++opening d m)++finalOpener d m::t.
Proof. rewrite <-app_assoc. now destruct d,m. Qed.
Lemma open_size prefix d m :
 length (prefix++opening d m)+1=length prefix+mathWidth d m.
Proof. rewrite length_app,<-assoc. now destruct d,m. Qed.
Theorem query state base prefix d m t :
 let pos:=base+length prefix+mathWidth d m in
 Safe base (prefix++beginToken d m++t) state ->
 let '(found,next):=search state d m pos t in
 found=shifted pos (closeAt d m t) /\ Safe pos t next.
Proof.
 intro pos. rewrite open_shape. unfold pos. rewrite <-assoc,<-open_size,<-plus_n_Sm,<-plus_n_O.
 apply lookup.
Qed.

Lemma skip_all n s:length (s:Text)<=n ->skipn n s=[].
Proof. revert n. induction s;intros [|n] H;try reflexivity;[inversion H|apply IHs,le_S_n,H]. Qed.
Lemma consume p s state n:Safe p s state -> Safe (p+n) (skipn n s) state.
Proof.
 intro S. destruct (le_choice n (length s)) as [N|N].
 - pose proof (advance p (firstn n s) (skipn n s) state) as A.
   rewrite take_drop,(Reload.keep_length _ _ (proj1 (le_bool _ _) N)) in A. exact (A S).
 - rewrite skip_all by exact N. apply cold.
   intros d m. exact (trans (proj1 (S d m)) (plus_both (le_n p) N)).
Qed.
Lemma advance_again p s state n k :n<=k ->
 Safe (p+n) (skipn n s) state -> Safe (p+k) (skipn k s) state.
Proof.
 intros L S. pose proof (consume _ _ _ (k-n) S) as C.
 rewrite <-assoc,(split_order _ _ (proj1 (le_bool _ _) L)) in C.
 assert (J:forall a b (s:Text),skipn b (skipn a s)=skipn (a+b) s)
    by (induction a;intros b [|x xs];try reflexivity;[destruct b;reflexivity|apply IHa]).
 rewrite J,(split_order _ _ (proj1 (le_bool _ _) L)) in C. exact C.
Qed.
Definition keyDollar s:=Nat.eqb (peek s) 36.
Definition keyDisplay s:=displayMath (peek s) (peek (skipn 1 s)).
Definition opens s:=openMath (peek s) (peek (skipn 1 s)).
Lemma begins s: opens s=true ->
 let d:=keyDollar s in let m:=keyDisplay s in
 s=beginToken d m++skipn (mathWidth d m) s.
Proof.
 unfold opens,keyDollar,keyDisplay. destruct s as [|c s];[discriminate|].
 destruct s as [|x s];cbn [peek skipn];unfold openMath,displayMath.
 - destruct (Nat.eqb c 36) eqn:E;[apply eqb_true in E;now subst|].
   now destruct (Nat.eqb c 92).
 - destruct (Nat.eqb c 36) eqn:E.
   + apply eqb_true in E. subst. destruct (Nat.eqb x 36) eqn:B;[apply eqb_true in B;now subst|reflexivity].
   + destruct (Nat.eqb c 92) eqn:C;[|discriminate]. apply eqb_true in C. subst.
     destruct (Nat.eqb x 40) eqn:X;[apply eqb_true in X;now subst|].
     destruct (Nat.eqb x 91) eqn:Y;[apply eqb_true in Y;now subst|discriminate].
Qed.

Require Import InlineProgram FormulaReceiptsProgram.
Require MarkdownGrammar FormulaReceipts.
Theorem cached_probe p raw s state:Safe p s state ->
 let '(hit,next):=probe state p raw s in
 hit=issue raw s /\ Safe (p+used s hit) (skipn (used s hit) s) next.
Proof.
 intro G. unfold probe,issue. cbv zeta.
 destruct (opens s) eqn:H.
 - pose proof (begins s H) as B. cbv zeta in B.
   unfold opens in H. rewrite (MarkdownGrammar.math_before_escape _ _ H).
   fold (keyDollar s) (keyDisplay s).
   set (d:=keyDollar s) in *. set (m:=keyDisplay s) in *.
   set (w:=mathWidth d m) in *.
   pose proof (query state p [] d m (skipn w s)) as Q.
   cbn [app length] in Q. rewrite <-plus_n_O,<-B in Q. fold w in Q.
   specialize (Q G).
   destruct (search state _ _ _ _) as [answer next]. destruct Q as [-> A].
   assert (S:skipUnit s=w) by (unfold skipUnit;now rewrite H).
   destruct (closeAt _ _ _) as [k|] eqn:C.
   + cbn [shifted option_map]. rewrite sub_plus.
     destruct (SourceLex.blank _) eqn:T;cbn [used];split;try reflexivity.
     * now rewrite S.
     * apply (advance_again p s next w);[|exact A].
       exact (trans (plus_left w k) (plus_left _ _)).
   + cbn [shifted option_map used]. rewrite S. now split.
 - unfold opens in H. pose proof (FormulaReceipts.nonmath _ _ H) as N.
   destruct (leading _ _ _);try contradiction;split;try reflexivity;apply consume,G.
Qed.

Lemma positive s r :s<>[] -> issue r s=None -> 0<used s None /\ used s None<=length s.
Proof.
 intros N _. unfold used,skipUnit. cbv zeta. destruct (opens s) eqn:E.
 - pose proof (begins s E) as B. unfold opens in E. rewrite E. fold (keyDollar s) (keyDisplay s).
   pose proof (f_equal (@length nat) B) as K. rewrite length_app in K.
   set (d:=keyDollar s) in *. set (m:=keyDisplay s) in *.
   assert (P:mathWidth d m=length (beginToken d m)) by now destruct d,m.
   split;[unfold mathWidth;destruct (andb _ _);apply le_n_S,le_0_n|].
   rewrite P. eapply trans;[apply plus_left|]. rewrite <-K. apply le_n.
 - unfold opens in E. rewrite E. unfold plainStep. destruct s as [|c t];[contradiction|].
   destruct t;[destruct (quotesNext _ _);split;constructor|]. destruct (andb _ _);split;repeat apply le_n_S;apply le_0_n.
Qed.
Lemma progress raw s : s<>[] -> 0<used s (issue raw s) /\ used s (issue raw s)<=length s.
Proof.
 intro N. destruct (issue raw s) as [r|] eqn:R;[|apply (positive _ raw N R)].
 unfold issue in R. cbv zeta in R. destruct (leading _ _ _);try discriminate.
 destruct (closeAt _ _ _) eqn:C;[|discriminate]. destruct (SourceLex.blank _);[discriminate|].
 injection R as R. subst r. cbn [used width]. split.
 - unfold mathWidth. destruct (andb _ _);[apply le_n_S,le_0_n|apply le_n_S,le_0_n].
 - exact (@start_limit _ _ s _ _ C).
Qed.

Fixpoint reference fuel base raw syntax:list (nat*Receipt):=
 match fuel,syntax with
 | 0,_|_,[]=>[]
 | S k,_::_=>let r:=issue raw syntax in let n:=used syntax r in
   recordHit base r (reference k (base+n) (skipn n raw) (skipn n syntax)) end.
Definition Cold base (state:Cache):=forall d m,state (bucket d m)<=base.
Theorem field_run fuel : forall base raw syntax cache,
 length syntax<=fuel -> Safe base syntax cache ->
 let '(hits,last):=runField fuel cache base raw syntax in
 hits=reference fuel base raw syntax /\ Cold (base+length syntax) last.
Proof.
 induction fuel as [|n IH];intros p raw s state B G.
 - destruct s;[split;[reflexivity|intros d m;apply G]|inversion B].
 - destruct s as [|c t];[split;[reflexivity|intros d m;apply G]|].
   set (s:=c::t). pose proof (cached_probe p raw s state G) as K.
   cbn [runField reference]. fold s.
   destruct (probe _ _ _ _) as [r next]. destruct K as [-> T].
   pose proof (progress raw s ltac:(discriminate)) as [P L].
   set (k:=used s (issue raw s)) in *.
   assert (F:length (skipn k s)<=n).
   { rewrite (consumed _ _ (proj1 (le_bool _ _) L)).
     destruct k;[inversion P|]. cbn [length] in B. apply le_S_n in B.
     change (length t-k<=n). eapply trans;[|exact B]. apply ParserBytes.sub_upper. }
   specialize (IH (p+k) (skipn k raw) _ next F T).
   destruct (runField n _ _ _ _) as [hits last]. destruct IH as [E H].
   rewrite (consumed _ _ (proj1 (le_bool _ _) L)),<-assoc,
     (split_order _ _ (proj1 (le_bool _ _) L)) in H.
   split;[now rewrite E|exact H].
Qed.
Print Assumptions cached_probe.
Print Assumptions field_run.

Require DelimiterCuts MergedRanges.
Theorem actual_site fuel raw s base p r :
 DelimiterCuts.In (p,r) (reference fuel base raw s) ->
 exists j,j<length s /\ p=base+j /\ issue (skipn j raw) (skipn j s)=Some r.
Proof.
 revert raw s base. induction fuel as [|fuel IH];intros raw [|x t] base H;try contradiction.
 cbn [reference] in H. set (s:=x::t). fold s in H.
 set (k:=used s (issue raw s)).
 assert (T:DelimiterCuts.In (p,r) (reference fuel (base+k) (skipn k raw) (skipn k s)) \/
              (base=p /\ issue raw s=Some r)).
 { unfold k. destruct (issue raw s) as [a|] eqn:E;[|now left].
   destruct H as [F|G];[right;now injection F;intros;subst|auto]. }
 destruct T as [T|[<- F]].
 - destruct (IH _ _ _ T) as [j [L [P C]]].
   exists (k+j). rewrite !MergedRanges.skip_sum. split;[|now rewrite assoc].
   assert (B:k<=length s) by (apply progress;discriminate).
   rewrite (consumed _ _ (proj1 (le_bool _ _) B)) in L.
   unfold lt. rewrite plus_n_Sm.
   pose proof (plus_both (le_n k) L) as K. now rewrite (split_order _ _ (proj1 (le_bool _ _) B)) in K.
 - exists 0. split;[apply le_n_S,le_0_n|split;[now rewrite <-plus_n_O|exact F]].
Qed.

Record Lane:=lane {opaque:bool; rawData:Text; syntaxData:Text}.
Definition stopAt base l:=base+length (syntaxData l).
Definition events base l:=
 if opaque l then [] else reference (length (syntaxData l)) base (rawData l) (syntaxData l).
Fixpoint actual ls state base:list (nat*Receipt):=
 match ls with []=>[]|l::t=>
 if opaque l then actual t state (stopAt base l) else
 let '(hits,next):=runField (length (syntaxData l)) state base (rawData l) (syntaxData l) in
 hits++actual t next (stopAt base l) end.
Fixpoint uncached ls base:list (nat*Receipt):=
 match ls with []=>[]|l::t=>events base l++uncached t (stopAt base l) end.
Theorem many ls:forall state base,Cold base state ->
 actual ls state base=uncached ls base.
Proof.
 induction ls as [|l t IH];intros state base C;[reflexivity|].
 cbn [actual uncached]. unfold events. destruct (opaque l).
 - apply IH. intros d m. exact (trans (C d m) (plus_left _ _)).
 - pose proof (field_run (length (syntaxData l)) base (rawData l) (syntaxData l) state
                  (le_n _) (cold _ _ _ C)) as Q.
   destruct (runField _ _ _ _ _) as [hits last]. destruct Q as [-> F]. now rewrite IH by exact F.
Qed.
Print Assumptions many.
Print Assumptions actual_site.
