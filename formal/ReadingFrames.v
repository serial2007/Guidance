(* Ruby anchors are trace events, not a raw substring search. The
   base and the reading have separate lexical scopes. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance Bridge
 Selection Restriction Damage SourceLex SourceMarkup AuthoringProgram CodeCell
 InlineProgram CallbackProgram ParserBytesProgram ParserBytes ParserPositions
 StyledWireProgram HtmlFields ReadingKernel ReadingProgram.
Require DelimiterCuts HtmlSequence AttributeCodec LinkLabel ScopeBoundaries.
Set Implicit Arguments.

Lemma text_identity a b : SourceLex.same a b=true -> a=b.
Proof.
 revert b. induction a as [|x a IH];intros [|y b];try reflexivity;try discriminate.
 cbn [SourceLex.same]. destruct (Nat.eqb x y) eqn:E;[|discriminate].
 apply eqb_true in E. now intros H;rewrite E,(IH _ H).
Qed.
Lemma group_identity a b : sameGroup a b=true ->
 a=b /\ exists i s,id a=Some i /\ reading a=Some s.
Proof.
 destruct a as [[i|] [s|] f],b as [[j|] [t|] g];try discriminate.
 unfold sameGroup,continues. cbn [id reading style]. intro H.
 apply andb_iff in H as [H G]. apply andb_iff in H as [H T].
 apply andb_iff in H as [H _]. apply andb_iff in H as [_ J].
 apply eqb_true in J. apply text_identity in T,G. subst. eauto.
Qed.
Fixpoint all_equal (a:Group) xs :=
 match xs with []=>True | b::t=>a=b /\ all_equal a t end.
Theorem maximal_group key_ tail :
 let '(xs,rest):=gather key_ tail in tail=xs++rest /\ all_equal key_ xs /\
 (match rest with []=>True | x::_=>sameGroup key_ x=false end).
Proof.
 induction tail as [|g t IH];[repeat split|]. cbn [gather].
 destruct (sameGroup key_ g) eqn:E.
 - destruct (gather key_ t) as [xs rest]. destruct IH as [U [A R]].
   split;[cbn [app];now f_equal|]. split;[split;[apply group_identity|]|];assumption.
 - split;[reflexivity|now split].
Qed.
Theorem cannot_bleed r f t : gather (group None r f) t=([],t).
Proof. now destruct t. Qed.

Lemma event_witness raw p events :
 any (candidate raw p) events=true -> exists n,
 DelimiterCuts.In (Characters HtmlText p n) events /\ addressed p n (length raw)=true.
Proof.
 induction events as [|e es IH];[discriminate|]. cbn [any].
 destruct (candidate raw p e) eqn:E.
 - intro. destruct e as [| | | | |t i n];try discriminate.
   cbn [candidate] in E. apply andb_iff in E as [P M]. apply eqb_true in P. subst i.
   unfold markup in M. apply andb_iff in M as [M _]. apply andb_iff in M as [T A].
   destruct t;try discriminate. exists n. split;[now left|exact A].
 - intro H. destruct (IH H) as [n [I A]]. exists n. split;[now right|exact A].
Qed.
Theorem tag_claim pre tail reply : bounded pre ->
 let raw:=encode (pre++60::tail) in permitted raw reply (length pre)=true ->
 exists n, ok reply=true /\ DelimiterCuts.In (Characters HtmlText (length (encode pre)) n) (delivered reply) /\
           addressed (length (encode pre)) n (length raw)=true.
Proof.
 intros B raw. unfold permitted,raw.
 rewrite (proj1 (@exact_position pre 60 tail B ltac:(apply le_bool;reflexivity))).
 intro H. apply andb_iff in H as [A E]. apply event_witness in E as [n [P N]].
 exists n. auto.
Qed.

Theorem aligned_reading l base key r : base<>[] ->
 publish l base key r true true true=(l++base++r,Some (length l,length l+length base)).
Proof.
 intro B. unfold publish,attach.
 assert (P:Nat.ltb (length l+length key) (length l+length key+length base)=true).
 { set (n:=length l+length key). destruct base;[contradiction|].
   cbn [length]. rewrite <-plus_n_Sm. apply le_bool,le_n_S,plus_left. }
 rewrite P,sub_plus. cbn [andb].
 rewrite (app_assoc key base), (app_assoc l), (app_assoc l key base).
 rewrite assoc in * || idtac.
 replace (length l+length key+length base) with (length ((l++key)++base)) by now rewrite !length_app.
 rewrite write_exact. cbn [app]. rewrite <-!app_assoc,write_exact. reflexivity.
Qed.
Theorem rejected l base key r valid seen block :
 (valid=false \/ seen=false \/ block=false \/ base=[]) ->
 publish l base key r valid seen block=(l++key++base++key++r,None).
Proof.
 unfold publish,attach. intros [A|[B|[C|D]]];[rewrite A;reflexivity|rewrite B;now destruct valid|rewrite C;now destruct valid,seen|rewrite D;cbn [length]].
 rewrite <-plus_n_O. rewrite Balance.never_self. now destruct valid,seen,block.
Qed.
Print Assumptions maximal_group.

Print Assumptions tag_claim.
Print Assumptions aligned_reading.
