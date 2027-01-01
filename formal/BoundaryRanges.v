(* CJK flanking and numeric ranges. Arbitrary Unicode predicates and
   candidate matches are allowed. Every inserted byte must be charged to
   a matched mark in this field, never an unfinished peer in another. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Bridge Selection Restriction Reload Damage ScopeBoundaries BoundaryKernel BoundaryProgram.
Require DelimiterCuts SourceLex GridHistory.
Definition safe size (s:Slots):=forall c w a,s c w=Some a ->
 accepts c w=true /\ a+w<=size.
Fixpoint within lo hi (xs:list Action):Prop:=
 match xs with []=>True| (p,_)::t=>lo<=p /\ p<=hi /\ within lo hi t end.
Lemma within_app lo hi a b:within lo hi a -> within lo hi b -> within lo hi (a++b).
Proof. induction a as [|[x e] a IH];cbn [within app];intuition. Qed.
Lemma fits_limit x n size:fits x n size=true ->x+n<=size.
Proof.
 unfold fits. intro H. apply andb_iff in H as [L R]. apply le_bool. exact (add_within _ _ _ L R).
Qed.
Lemma set_slot size m s v : safe size s -> accepts (unit m) (width m)=true ->
 (forall k,v=Some k -> k+width m<=size) -> safe size (update s m v).
Proof.
 intros A B V c n k. unfold update. destruct (andb _ _) eqn:E;[|apply A].
 apply andb_iff in E as [C N]. apply eqb_true in C,N. subst. intro E. auto.
Qed.
Lemma opened size m s:safe size s -> accepts (unit m) (width m)=true ->
 start m+width m<=size ->safe size (beginMark s m).
Proof.
 intros A B L. unfold beginMark. destruct (opening _ _ _ _ _);[|exact A].
 apply set_slot;auto. intros k E;now injection E as <-.
Qed.
Theorem one size s m:
 safe size s -> let '(next,ops):=visit size s m in safe size next /\ within 0 size ops.
Proof.
 intro A. unfold visit. destruct (andb _ _) eqn:E;[|auto].
 apply andb_iff in E as [B L]. apply fits_limit in L.
 assert (K:start m<=size) by exact (trans (plus_left _ _) L).
 destruct (numeric _ _ _ _);[cbn [within];auto using le_0_n|].
 destruct (s (unit m) (width m)) as [a|] eqn:G;[|split;[apply opened;assumption|exact I]].
 destruct (closing _ _ _);[|split;[apply opened;assumption|exact I]].
 split;[apply set_slot;try assumption;discriminate|].
 pose proof (proj2 (A _ _ _ G)) as F. assert (D:a<=size) by exact (trans (plus_left _ _) F).
 destruct (atLeft m a),(atRight m a);cbn [app within];repeat split;auto using le_0_n.
 split;[exact A|exact I].
Qed.
Theorem all_cuts size marks:forall s,safe size s ->within 0 size (collect size s marks).
Proof.
 induction marks as [|m ms IH];intros s S;[exact I|].
 pose proof (one _ _ m S) as H. cbn [collect]. destruct (visit _ _ _).
 destruct H as [U V]. apply within_app;[exact V|apply IH,U].
Qed.
Theorem numeric_only size s m :
 numeric (unit m) (width m) (leftDigit m) (rightDigit m)=true ->
 fits (start m) (width m) size=true ->
 unit m=126 /\ width m=1 /\ visit size s m=(s,[(start m,Slash)]).
Proof.
 intros N F. unfold visit. rewrite N,F. unfold numeric in N.
 apply andb_iff in N as [N _]. apply andb_iff in N as [N _]. apply andb_iff in N as [W U].
 apply eqb_true in W,U. now rewrite W,U.
Qed.
Theorem close_local size s m a :
 safe size s ->s (unit m) (width m)=Some a ->
 closing true (prevSpace m) (Nat.ltb (a+width m) (start m))=true ->
 numeric (unit m) (width m) (leftDigit m) (rightDigit m)=false ->
 fits (start m) (width m) size=true ->
 a+width m<start m /\ start m+width m<=size /\
 fst (visit size s m) (unit m) (width m)=None /\
 (forall c w, c<>unit m \/ w<>width m -> fst (visit size s m) c w=s c w).
Proof.
 intros S G C N F. unfold visit. rewrite (proj1 (S _ _ _ G)),N,F,G,C.
 unfold closing in C. apply andb_iff in C as [_ L].
 split;[apply le_bool,L|]. split;[apply fits_limit,F|].
 cbn [fst andb]. unfold update. rewrite !self_equal. split;[reflexivity|].
 intros c w A. destruct (andb _ _) eqn:E;[|reflexivity].
 apply andb_iff in E as [I J]. apply eqb_true in I,J. tauto.
Qed.

(* A logical ordering of the emitted pairs. Equal offsets need no
   reordering for the location theorem. Both possible orders are safe. *)
Fixpoint sorted lo hi xs:Prop:=match (xs:list Action) with
 | []=>lo<=hi | (p,_)::t=>lo<=p /\ sorted p hi t end.
Fixpoint order (x:Action) (xs:list Action) :=
 match xs with []=>[x]|y::t=>if Nat.leb (fst x) (fst y) then x::xs else y::order x t end.
Fixpoint arrange xs:=match xs with []=>[]|h::t=>order h (arrange t) end.
Lemma relax low high xs next: sorted low high xs -> next<=low -> sorted next high xs.
Proof.
 intros H L. destruct xs as [|[p e] t];[exact (trans L H)|].
 destruct H as [P T]. split;[exact (trans L P)|exact T].
Qed.
Lemma ordered xs:forall low high p e, sorted low high xs ->
 low<=p -> p<=high -> sorted low high (order (p,e) xs).
Proof.
 induction xs as [|[q v] t IH];intros low high p e S L R;[now split|].
 destruct S as [A D]. cbn [order fst].
 destruct (Nat.leb p q) eqn:E.
 - apply le_bool in E. repeat split;assumption.
 - apply GridHistory.outside_bound in E. split;[exact A|]. apply IH;try assumption. exact (trans (le_S _ _ (le_n _)) E).
Qed.
Lemma sorted_result xs:forall lo hi,lo<=hi ->within lo hi xs ->sorted lo hi (arrange xs).
Proof.
 induction xs as [|[p e] t IH];intros lo hi B C;[exact B|].
 destruct C as [L [R T]]. apply ordered;auto.
Qed.
Definition inserted e:=match e with Slash=>1 | Comment=>7 end.
Fixpoint overhead ops :=match (ops:list Action) with
 | []=>0|(_,e)::t=>inserted e+overhead t end.
Inductive Annotated :Text->Text->Prop:=
| endOfLine s: Annotated s s
| copyThen pre e s wire:Annotated s wire ->Annotated (pre++s) (pre++insert e++wire).
Definition feeds:=SourceLex.countIf (Nat.eqb LF).
Lemma feeds_join u v:feeds (u++v)=feeds u+feeds v.
Proof.
 unfold feeds. induction u;[reflexivity|]. cbn [app SourceLex.countIf]. rewrite IHu. now destruct (Nat.eqb _ _).
Qed.
Lemma same_lines raw cooked :Annotated raw cooked -> feeds cooked=feeds raw.
Proof. intro A. induction A;[reflexivity|]. rewrite !feeds_join,IHA. now destruct e. Qed.
Lemma sorted_end a b xs:sorted a b xs ->a<=b.
Proof.
 revert a. induction xs as [|[p e] t IH];intros a S;[exact S|]. exact (trans (proj1 S) (IH p (proj2 S))).
Qed.
Theorem traced s ops :forall a,sorted a (length s) ops ->
 Annotated (skipn a s) (weave s a ops) /\
 length (weave s a ops)=length (skipn a s)+overhead ops.
Proof.
 induction ops as [|[p e] t IH];intros a S;[split;[constructor|cbn [overhead weave];now rewrite <-plus_n_O]|].
 destruct S as [L R]. destruct (IH p R) as [K Q].
 pose proof (concat_skipn s a (p-a)) as F. rewrite (split_order _ _ (proj1 (le_bool _ _) L)) in F.
 cbn [weave overhead]. rewrite F. split;[constructor;exact K|].
 rewrite !length_app,Q. assert (B:length (insert e)=inserted e) by now destruct e.
 rewrite B,<-!assoc. now rewrite (assoc (inserted e)),(comm (inserted e)),<-assoc.
Qed.
Definition decorated s ms:=weave s 0 (arrange (collect (length s) fresh ms)).
Theorem one_field s ms :
 Annotated s (decorated s ms) /\ feeds (decorated s ms)=feeds s.
Proof.
 assert (S:safe (length s) fresh) by (intros c w a E;discriminate).
 pose proof (sorted_result _ 0 _ (le_0_n _) (all_cuts _ ms fresh S)) as B.
 pose proof (proj1 (traced _ _ _ B)) as A. exact (conj A (same_lines _ _ A)).
Qed.
Theorem after_insert s ms t:
 feeds (decorated s ms++t)=feeds s+feeds t.
Proof. rewrite feeds_join. now rewrite (proj2 (one_field _ _)). Qed.
Lemma split_source prefix tail i :
 i<=length (prefix:Text) ->skipn i (prefix++tail)=skipn i prefix++tail.
Proof.
 revert i. induction prefix;intros [|i] B;try reflexivity;[inversion B|].
 apply IHprefix,le_S_n,B.
Qed.
Theorem inherited_columns s ms:
 forall pre c post, s=pre++c::post ->
 exists left right,decorated s ms=left++c::right /\ feeds left=feeds pre /\
 length pre<=length left.
Proof.
 pose proof (proj1 (one_field s ms)) as A.
 generalize dependent (decorated s ms). clear ms. intros t A.
 induction A as [text|prefix e source wire R IH];intros pre c post G.
 - exists pre,post. auto using le_n.
 - destruct (Nat.leb (S (length pre)) (length prefix)) eqn:L;[apply le_bool in L|apply GridHistory.outside_bound in L].
   + assert (W:prefix=pre++c::skipn (S (length pre)) prefix).
     {
       pose proof (concat_skipn prefix 0 (S (length pre))) as U. cbn [Nat.add skipn] in U.
       unfold selected in U. cbn [skipn] in U.
       assert (K:firstn (S (length pre)) prefix=pre++[c]).
       { assert (P:forall n t (a:Text),n<=length a -> firstn n (a++t)=firstn n a).
         { induction n;intros t [|x a] C;try reflexivity;[inversion C|].
           cbn [app firstn]. now rewrite IHn by now apply le_S_n. }
         rewrite <-(P _ source _ L).
         assert (E:prefix++source=pre++c::post) by assumption.
         rewrite E. change (firstn (S (length pre)) (pre++[c]++post)=pre++[c]).
         rewrite app_assoc. replace (S (length pre)) with (length (pre++[c])) by
             (rewrite length_app;cbn [length];now rewrite <-plus_n_Sm,<-plus_n_O). apply keep_prefix. }
       rewrite K,<-app_assoc in U. exact U. }
     rewrite W,<-app_assoc. eexists. eexists. split;[reflexivity|]. auto using le_n.
   + apply le_S_n in L.
     assert (E:source=skipn (length prefix) pre++c::post).
     { apply (f_equal (skipn (length prefix))) in G. rewrite drop_prefix,split_source in G by assumption. exact G. }
     destruct (IH _ _ _ E) as [l [r [T [B M]]]].
     exists (prefix++insert e++l),r. rewrite T,<-!app_assoc. split;[reflexivity|].
     assert (U:pre=prefix++skipn (length prefix) pre).
     { assert (Q:firstn (length prefix) pre=prefix).
       { clear -L G. revert pre L G. induction prefix;intros [|x pre] L G;try reflexivity;[inversion L|].
         injection G as P T. cbn [length firstn]. f_equal;[congruence|apply IHprefix;[apply le_S_n,L|exact T]]. }
       rewrite <-(take_drop pre (length prefix)) at 1. now rewrite Q. }
     rewrite U,!feeds_join,!length_app,B. split;[now destruct e|].
     apply plus_both;[constructor|]. rewrite comm. exact (trans M (plus_left _ _)).
Qed.
Print Assumptions one_field.
Print Assumptions inherited_columns.
Print Assumptions close_local.
Print Assumptions numeric_only.
