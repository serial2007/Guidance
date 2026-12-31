(* Locate the single-column object at a Qt coordinate by walking the
   derived lexer stream. No object name, sublist or source address comes
   from the request. A literal column is not an object authorization. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering Kernel NativeEdit StringEditor
 Rank Balance Selection Restriction SourceMarkup DelimiterLocation
 NotificationPairing OccurrenceClosure RecoveryPath RecoveryTotal ObjectBinding.
Set Implicit Arguments.

Definition countOf (prose:SourceMarkup.Token->nat) t :=
 match identityOf t with Some _=>1 | None=>prose t end.
Definition addObject (v:option (nat*ObjectKey)) :=
 match v with Some (n,item)=>Some (S n,item) | None=>None end.
Fixpoint atPoint prose items i :=
 match items with
 | []=>None
 | t::ts=>
    match identityOf t with
    | Some id=>match i with 0=>Some (0,id) | S k=>addObject (atPoint prose ts k) end
    | None=>if Nat.ltb i (prose t) then None else atPoint prose ts (i-prose t)
    end
 end.

Lemma shift_rank items : forall a b, length (entries items a)=length (entries items b).
Proof.
 induction items as [|t ts IH];intros a b;[reflexivity|].
 cbn [entries]. destruct (identityOf t);cbn [length];[f_equal|];apply IH.
Qed.
Lemma rank_head t pre :
 ordinal (t::pre)=match identityOf t with Some _=>S (ordinal pre) | None=>ordinal pre end.
Proof.
 unfold ordinal. cbn [entries]. destruct (identityOf t);cbn [length];[f_equal|];apply shift_rank.
Qed.

Theorem at_point_exact prose items i n id :
 atPoint prose items i=Some (n,id) <->
 exists pre t post, items=pre++t::post /\ identityOf t=Some id /\
     columns (countOf prose) pre=i /\ ordinal pre=n.
Proof.
 split.
 - revert i n. induction items as [|x xs IH];intros i n;[discriminate|].
   cbn [atPoint]. destruct (identityOf x) as [k|] eqn:X.
   + destruct i as [|i].
     * intro H. injection H as N K. subst. exists [],x,xs. repeat split;auto.
     * destruct (atPoint prose xs i) as [[j u]|] eqn:E;[|discriminate].
       intro H. injection H as N K. subst n u.
       destruct (IH i j E) as [p [t [q [-> [D [C O]]]]]].
       exists (x::p),t,q. cbn [app columns]. rewrite rank_head,C,O.
       unfold countOf at 1. rewrite X. auto.
   + destruct (Nat.ltb i (prose x)) eqn:L;[discriminate|].
     intro H. destruct (IH _ _ H) as [p [t [q [-> [D [C O]]]]]].
     exists (x::p),t,q. cbn [app columns]. rewrite rank_head,C,O.
     unfold countOf at 1. rewrite X,(split_order _ _ (less_true _ _ L)). auto.
 - intros [pre [t [post [-> [D [<- <-]]]]]].
   induction pre as [|x pre IH].
   + cbn [app atPoint columns]. rewrite D. reflexivity.
   + cbn [app atPoint columns]. rewrite rank_head. unfold countOf at 1 3 5.
     destruct (identityOf x);[cbn [Nat.add];now rewrite IH|].
     now rewrite not_beyond_start,sub_plus.
Qed.

(* The object-stream zipper checks count, content and identity at
   this ordinal, distinct from the physical rank of its text. *)
Definition resolve prose items observed i :=
 match atPoint prose items i with
 | None=>None
 | Some (n,id)=>match RecoveryTotal.nth (project (entries items 0) observed) n with
       | Some (Some a)=>Some (n,id,a)
       | _=>None end end.

Theorem resolved_iff prose items observed i n id a :
 resolve prose items observed i=Some (n,id,a) <->
 exists pre t post,items=pre++t::post /\ identityOf t=Some id /\
    countOf prose t=1 /\ columns (countOf prose) pre=i /\ ordinal pre=n /\
    length (entries items 0)=length observed /\
    RecoveryTotal.nth observed n=Some (Some id) /\ a=rawSize pre.
Proof.
 unfold resolve. split.
 - destruct (atPoint prose items i) as [[j u]|] eqn:A;[|discriminate].
   destruct (RecoveryTotal.nth _ j) as [[v|]|] eqn:E;try discriminate.
   intro H. injection H as J U V. subst j u v.
   apply at_point_exact in A as [p [t [q [D [K [P O]]]]]].
   subst n. apply (@object_at_iff items p t q id observed a D K) in E as [L E].
   exists p,t,q. split;[exact D|]. split;[exact K|].
   split;[unfold countOf;now rewrite K|]. auto.
 - intros [p [t [q [D [K [_ [P [O [L E]]]]]]]]].
   assert (A:atPoint prose items i=Some (n,id)) by
     (apply at_point_exact;exists p,t,q;auto).
   subst n. rewrite A,(proj2 (@object_at_iff items p t q id observed a D K) (conj L E)).
   reflexivity.
Qed.
Print Assumptions at_point_exact.
Print Assumptions resolved_iff.
