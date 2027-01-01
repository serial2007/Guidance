(* Transport the actual first-block key through the whole group, then
   decode the table field or standalone fenced spelling independently. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering NativeEdit StringEditor Rank Balance
 Damage ScopeBoundaries SourceLex SourceMarkup CodeGroupProgram.
Require ReadingFrames StyledCodeField CodeCell SourceLayers BlockCodec FenceWriter.
Open Scope md_scope.
Set Implicit Arguments.

Lemma same_cell a b : sameCell a b=true -> a=b.
Proof.
 destruct a as [[i j]|],b as [[k l]|];try discriminate;[|reflexivity].
 cbn [sameCell]. intro E. apply andb_iff in E as [A B]. apply eqb_true in A,B. now subst.
Qed.
Lemma matching a b:matches a b=true -> exists k,identity a=Some k /\ identity b=Some k.
Proof.
 unfold matches. destruct (identity a) as [[i f l t]|],(identity b) as [[j g v u]|];try discriminate.
 intro E. apply andb_iff in E as [E C]. apply andb_iff in E as [E V].
 apply andb_iff in E as [I F]. cbn [serial fence language table] in *.
 apply eqb_true in I,F. apply ReadingFrames.text_identity in V. apply same_cell in C.
 subst. eauto.
Qed.
Fixpoint owns key_ xs:=match xs with
 | []=>True | h::t=>identity key_=identity h /\ identity h<>None /\ owns key_ t end.
Lemma maximal b t :
 let '(ls,r):=advance b t in
 t=ls++r /\ owns b ls /\ match r with []=>True | h::_=>matches b h=false end.
Proof.
 induction t as [|h t IH];[repeat split|]. cbn [advance]. destruct (matches b h) eqn:H.
 - destruct (advance b t) as [ls r]. destruct IH as [T [O E]].
   destruct (matching b h H) as [k [A B]]. cbn [app owns]. rewrite T,A,B. repeat split;try assumption;discriminate.
 - split;[reflexivity|now split].
Qed.
Definition represent g:=match g with
 | []=>[] | h::_=>map (fun b=>(identity h,payload b)) g end.
Lemma coherent h t:owns h t ->
 represent (h::t)=map (fun b=>(identity b,payload b)) (h::t).
Proof.
 intro O. cbn [represent map]. f_equal. induction t as [|x t IH];[reflexivity|].
 destruct O as [E [_ O]]. cbn [map]. f_equal;[now rewrite E|now apply IH].
Qed.
Theorem sections_exact fuel:forall xs,length xs<=fuel ->
 flat_map represent (sections fuel xs)=map (fun b=>(identity b,payload b)) xs.
Proof.
 induction fuel as [|n IH];intros [|h t] H;try reflexivity;try solve [inversion H].
 cbn [length] in H. apply le_S_n in H.
 pose proof (maximal h t) as M. cbn [sections]. destruct (advance h t) as [ls r].
 destruct M as [T [O Q]]. subst t. rewrite length_app,comm in H.
 change (represent (h::ls)++flat_map represent (sections n r)=
   map (fun b=>(identity b,payload b)) ((h::ls)++r)).
 now rewrite coherent,InlineScope.map_concat,(IH r (trans (plus_left _ _) H)).
Qed.
Theorem code_owner refs head col align rank k s t style mode :
 let b:=block (Some k) s in
 let '(inside_,_):=advance b t in
 let content:=flatten (rows s (map payload inside_)) in
 let field:=SourceLayers.ownedField refs head col align rank
                (StyledCodeField.styledField (language k) style content) in
 let attrs:=(rawASCII "lang",language k)::[(rawASCII "style",style)] in
 owns b inside_ /\
 SourceLayers.displayed field=[SourceLayers.inkOf 0
    [HtmlFace "code" "code" attrs (authorStyles attrs)] (CodeRun content)] /\
 BlockCodec.readBlock (FenceWriter.encode content (language k) mode)=
   Some (BlockCodec.data mode (language k) content).
Proof.
 intro b. pose proof (maximal b t) as G.
 destruct (advance b t) as [inside_ tail]. cbn zeta. split;[apply G|].
 split;[apply StyledCodeField.all_styles|apply BlockCodec.full_block].
Qed.
Print Assumptions sections_exact.
Print Assumptions code_owner.
