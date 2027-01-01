(* The C++ loop uses two partitions. A strike spans any number of
   differently starred runs. Within that span only bold/italic matter.
   The reconstruction theorem distinguishes equal-looking occurrences. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Operations StringEditor Rank Balance Bridge Restriction
 ScopeBoundaries SourceLex SourceMarkup AuthoringProgram EmphasisProgram Emphasis
 CodeSpanProgram CodeStream NestingProgram ReadingWire.
Set Implicit Arguments.
Fixpoint checked outer first (xs:list Piece):Prop:=
 match xs with []=>True | h::t=>compatible outer first h=true /\ checked outer first t end.
Definition verified outer g:=match g with
 | []=>False | p::rest=>checked outer p rest end.
Fixpoint partitioned outer gs:Prop:=
 match gs with []=>True | g::t=>verified outer g /\ partitioned outer t end.
Lemma more outer p tail :
 let '(l,r):=extend outer p tail in
 tail=l++r /\ checked outer p l /\
 (match r with []=>True | q::_=>compatible outer p q=false end).
Proof.
 induction tail as [|q t IH];[repeat split|]. cbn [extend].
 destruct (compatible outer p q) eqn:C.
 - destruct (extend outer p t) as [l r]. destruct IH as [E [V M]].
   split;[cbn [app];now f_equal|]. split;[split;assumption|exact M].
 - split;[reflexivity|now split].
Qed.
Definition pieces gs:=flat_map (fun xs:list Piece=>xs) gs.
Lemma ordered outer fuel : forall xs,length xs<=fuel ->
 let gs:=groups outer fuel xs in
 pieces gs=xs /\ partitioned outer gs.
Proof.
 induction fuel as [|n IH];intros [|p t] L;try solve [split;[reflexivity|exact I]|inversion L].
 pose proof (more outer p t) as M. cbn [groups]. destruct (extend outer p t) as [l r].
 destruct M as [E [A _]]. subst t. cbn [length] in L. apply le_S_n in L.
 rewrite length_app,comm in L.
 destruct (IH r (trans (plus_left _ _) L)) as [P V].
 split.
 - change (p::(l++pieces (groups outer n r))=p::(l++r)). now rewrite P.
 - split;[exact A|exact V].
Qed.
Theorem same_style outer p q : compatible outer p q=true ->
 if strike (masked outer (face p)) then
   outer=false /\ strike (face p)=true /\ strike (face q)=true
 else masked outer (face p)=masked outer (face q).
Proof.
 unfold compatible. cbn zeta. destruct (strike (masked _ _)) eqn:A.
 - intro H. destruct outer;[discriminate|]. repeat split;assumption.
 - intro E. apply no_merge,eqb_true,E.
Qed.
Definition project outer p :=
 if strike (masked outer (face p)) then marks false false true else masked outer (face p).
Lemma equal_key outer p q:compatible outer p q=true -> project outer p=project outer q.
Proof.
 intros H. pose proof (same_style outer p q H) as D.
 unfold project. destruct (strike (masked outer (face p))) eqn:P.
 - destruct D as [-> [_ Q]]. unfold masked. cbn. now rewrite Q.
 - now rewrite <-D,P.
Qed.
Definition identity outer p:=(project outer p,NestingProgram.text p,quoted p).
Definition readGroup outer g:=
 match g with
 | []=>[]
 | h::_=>map (fun p=>(project outer h,NestingProgram.text p,quoted p)) g end.
Lemma read_one_group outer g : verified outer g ->
 readGroup outer g=map (identity outer) g.
Proof.
 destruct g as [|h t];[contradiction|]. intro V. cbn [readGroup map]. f_equal.
 induction t as [|q t IH];[reflexivity|]. destruct V as [C H]. cbn [map].
 unfold identity. rewrite (equal_key outer h q C) at 1. f_equal. apply IH,H.
Qed.
Lemma all_groups outer gs: partitioned outer gs ->
 flat_map (readGroup outer) gs=map (identity outer) (pieces gs).
Proof.
 induction gs as [|g t IH];[reflexivity|]. intros [V W].
 change (readGroup outer g++flat_map (readGroup outer) t= map (identity outer) (g++pieces t)).
 rewrite InlineScope.map_concat,IH,read_one_group;auto.
Qed.
Theorem actual_partition outer xs :
 let gs:=groups outer (length xs) xs in
 pieces gs=xs /\ flat_map (readGroup outer) gs=map (identity outer) xs.
Proof.
 intro gs. destruct (@ordered outer (length xs) xs (le_n _)) as [E K].
 fold gs in E,K. split;[exact E|]. rewrite all_groups;[now rewrite E|exact K].
Qed.
Lemma flags p : let outer:=project false p in let inner:=project true p in
 marks (bold inner) (italic inner) (strike outer)=face p.
Proof. destruct p as [[b i []] s q];reflexivity. Qed.
Theorem protected_run a b refs prior tail :
 needsEdge a b=true ->
 append a b=a++separator++b /\
 nextToken refs prior (separator++tail)=take (length separator) comment.
Proof. unfold append. intros ->. split;[reflexivity|apply silent]. Qed.
Lemma wrap_base m s:Base s -> clear (wrap m s).
Proof.
 intro B. pose proof (no_earlier_base B) as C. unfold wrap.
 apply join;[destruct m as [b i []];unfold deletion;cbn;characters|].
 assert (H:clear (stars m)) by (destruct m as [[] [] d];unfold stars;cbn;characters).
 apply join;[exact H|]. apply join;[exact C|]. apply join;[exact H|].
 destruct m as [b i []];unfold deletion;cbn;characters.
Qed.
Print Assumptions actual_partition.
Print Assumptions flags.
