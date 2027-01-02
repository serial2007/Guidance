(* Ranges for the native descending search. The candidate QStringView
   excludes the last line terminator. A position may count the virtual
   terminator at EOF, but no issued slice can contain that terminator. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender StringEditor Operations Balance Rank Restriction
 SourceLex SourceBlocks ReferenceProgram References ReferenceSearch
 ReferenceSelection ScopeBoundaries.
Require ImageTarget InlineScope CallbackProgram DelimiterCuts.
Set Implicit Arguments.

Fixpoint firstColon (s:Text) :=
 match s with []=>None | c::t=>
  if andb (Nat.eqb c 93) (headIs (Nat.eqb 58) t) then Some 0
  else MathProgram.bump 1 (firstColon t) end.

Definition wireOf ls:=wireLines (map data ls).
Lemma whole h t : wireOf (h::t)=textOf (h::t)++[LF].
Proof.
 revert h. induction t as [|l t IH];intro h.
 - change ((data h++[LF])++[]=((data h++[])++[LF])). now rewrite !append_nil.
 - change ((data h++[LF])++wireOf (l::t)=(data h++LF::textOf (l::t))++[LF]).
   rewrite IH,<-!app_assoc. reflexivity.
Qed.
Lemma wire_join a b : wireOf (a++b)=wireOf a++wireOf b.
Proof.
 induction a as [|h t IH];[reflexivity|].
 change ((data h++[LF])++wireOf (t++b)=((data h++[LF])++wireOf t)++wireOf b).
 now rewrite IH,app_assoc.
Qed.

Lemma partition {A} k (ls:list A) :
 firstn k ls++skipn k ls=ls.
Proof. revert ls. induction k;intros [|l t];try reflexivity. cbn. now rewrite IHk. Qed.
Theorem certified_is_original read rows out r :
 Collect read rows out -> DelimiterCuts.In r out ->
 exists before after,wireOf rows=before++spelling r++LF::after /\
  selected (wireOf rows) (length before) (length (spelling r))=spelling r.
Proof.
 intro D. induction D as [|h t more _ _ IH|h t k more H V P D IH];intro I;[contradiction| |].
 - destruct (IH I) as [a [b [E _]]]. exists ((data h++[LF])++a),b.
   change (wireOf (h::t)) with ((data h++[LF])++wireOf t).
   rewrite E,app_assoc. split;[reflexivity|apply copy_exact].
 - pose proof (partition k (h::t)) as Q.
   pose proof (wire_join (firstn k (h::t)) (skipn k (h::t))) as A. rewrite Q in A.
   destruct I as [<-|I].
   + destruct k as [|k];[destruct V as [F _];inversion F|].
     exists [],(wireOf (skipn (S k) (h::t))). rewrite A.
     change (firstn (S k) (h::t)) with (h::firstn k t).
     rewrite whole,<-app_assoc. split;[reflexivity|apply (copy_exact [] _ _)].
   + destruct (IH I) as [a [b [E _]]].
     exists (wireOf (firstn k (h::t))++a),b. rewrite A,E,app_assoc.
     split;[reflexivity|apply copy_exact].
Qed.

Lemma original_rows read raw : wireOf (prepare read raw)=raw++[LF].
Proof.
 unfold prepare. destruct (physical raw) as [|x xs] eqn:E.
 - unfold physical in E. discriminate.
 - assert (T:physicalText (x::xs)=raw).
   { rewrite <-E. unfold physical. pose proof (every_unit_covered raw) as P.
     destruct (EditRender.split raw). exact P. }
   change (wireOf (rowsOf (CallbackProgram.collect read (ParserBytesProgram.encode raw)) 0 (x::xs))=raw++[LF]).
   assert (L:forall es start ys,map data (rowsOf es start ys)=ys).
   { intros es start ys. revert start. induction ys;intro i;[reflexivity|].
     cbn [rowsOf map data]. now rewrite IHys. }
   generalize (CallbackProgram.collect read (ParserBytesProgram.encode raw)). intro es.
   change (wireOf (line x (seen 0 es)::rowsOf es (0+length (ParserBytesProgram.encode x)+1) xs)=raw++[LF]).
   rewrite whole. unfold textOf. cbn [map data]. now rewrite L,T.
Qed.

Theorem delivered_range read raw r :
 DelimiterCuts.In r (declarations read raw) ->
 exists before after,raw=before++spelling r++after /\
   selected raw (length before) (length (spelling r))=spelling r.
Proof.
 intro I. pose proof (proj1 (declarations_from_source read raw)) as D.
 destruct (certified_is_original r D I) as [a [b [W S]]].
 rewrite original_rows in W. clear -W.
 assert (cancel:forall (l t:Text) x,l++[x]=t++[x] -> l=t).
 { induction l as [|c l IH];intros [|d t] x H;[reflexivity| | |].
   - destruct t;discriminate.
   - destruct l;discriminate.
   - injection H as -> E. f_equal. exact (IH t x E). }
 destruct b as [|c t].
 - exists a,[]. rewrite append_nil. rewrite (cancel raw (a++spelling r) LF)
    by now rewrite <-app_assoc. split;[reflexivity|].
   pose proof (copy_exact a (spelling r) []) as C. now rewrite append_nil in C.
 - assert (last:forall (u:Text) x y l,(u++[x]=l++[y]) -> x=y).
   { intros u x y l. intro H.
     pose proof (f_equal reverseText H) as J.
     rewrite !ImageTarget.back_join in J. now injection J. }
   assert (snoc:forall ys:Text, ys<>[] -> exists z k,ys=z++[k]).
   { induction ys as [|u ys IH];[contradiction|].
     intros _. destruct ys as [|z zs].
     - now exists [],u.
     - destruct (IH ltac:(discriminate)) as [v [k E]]. exists (u::v),k. now rewrite E. }
   destruct (snoc (c::t) ltac:(discriminate)) as [v [k Q]].
   rewrite Q in W.
   change (raw++[LF]=a++spelling r++(LF::v)++[k]) in W.
   rewrite !app_assoc in W.
   pose proof (last _ _ _ _ W) as R. subst k.
   apply cancel in W. rewrite <-!app_assoc in W.
   exists a,(LF::v). rewrite W. split;[reflexivity|apply copy_exact].
Qed.
