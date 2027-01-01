(* No precomputed lexical classification is needed for an inline code
   paragraph. Even markup-looking first units cannot start a block. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Damage ScopeBoundaries SourceLex ContainerProgram FenceProgram FenceLexer
 RetainedRows CodeSpanProgram CodePayload CodeSpan EmphasisProgram.
Require InlineScope.

Lemma no_lf s : noBreak s=false -> RetainedRows.plain s=true.
Proof.
 unfold noBreak. induction s as [|x xs IH];[reflexivity|].
 cbn [any RetainedRows.plain]. unfold LF. destruct (Nat.eqb 10 x) eqn:E;[discriminate|].
 destruct (Nat.eqb x 10) eqn:F;[apply eqb_true in F;subst;discriminate|auto].
Qed.
Lemma combine s t :
 RetainedRows.plain s=true -> RetainedRows.plain t=true -> RetainedRows.plain (s++t)=true.
Proof.
 induction s;[auto|]. cbn [RetainedRows.plain app]. destruct (Nat.eqb a LF);[discriminate|auto].
Qed.
Lemma inline_plain protect s:
 RetainedRows.plain (writeCode protect s)=true.
Proof.
 destruct (body_exact protect s) as [_ [_ [P _]]]. apply no_lf in P.
 unfold writeCode. set (v:=payload _ _). fold v in P.
 assert (F:RetainedRows.plain (fence v)=true).
 { unfold fence. now destruct (any _ _). }
 apply combine;[exact F|]. apply combine;[|exact F].
 unfold insideCode. destruct (padding v);[|exact P].
 cbn [RetainedRows.plain]. apply combine;[exact P|reflexivity].
Qed.
Lemma marks_plain m s : RetainedRows.plain s=true -> RetainedRows.plain (wrap m s)=true.
Proof.
 intro P. unfold wrap. assert (D:RetainedRows.plain (deletion m)=true) by (destruct m as [[] [] []];reflexivity).
 assert (S:RetainedRows.plain (stars m)=true) by (destruct m as [[] [] []];reflexivity).
 repeat apply combine;assumption.
Qed.

Lemma tick_tail s :rowText (s++[96])=s++[96].
Proof.
 induction s;[reflexivity|]. cbn [app rowText]. rewrite IHs. destruct s;reflexivity.
Qed.
Lemma tick_short x t :Nat.eqb x 96=false ->
 readFence (96::x::t++[96])=None /\
 readFence (96::96::x::t++96::[96])=None.
Proof.
 intro X. unfold readFence.
 change (nativeRow (rowText ((96::[x])++t++[96]))=None /\
         nativeRow (rowText ((96::96::[x])++t++[96]++[96]))=None).
 rewrite !app_assoc,!tick_tail. cbn [app]. split.
 - destruct t;unfold nativeRow;cbn [indent app Nat.eqb];unfold classifyRun;cbn [countRun];now rewrite X.
 - unfold nativeRow;cbn [indent app Nat.eqb];unfold classifyRun;cbn [countRun];now rewrite X.
Qed.
Lemma two_tick s protect:
 exists t,writeCode protect s=96::t /\ readFence (96::t)=None.
Proof.
 destruct (body_exact protect s) as [N _].
 destruct (CodeSpan.padded_edges N) as [A [B _]].
 unfold writeCode. cbv zeta. unfold fence.
 destruct (insideCode _) as [|x t];[contradiction|].
 change (Nat.eqb 96 x=false) in B. rewrite <-CodeSpan.mirror_tick in B.
 destruct (tick_short x t B) as [L R].
 destruct (any _ _);eexists;split;[reflexivity|exact R|reflexivity|exact L].
Qed.
Lemma not_an_opener m s protect:
 let x:=wrap m (writeCode protect s) in
 x<>[] /\ kind (scan beginScope x)=Prose /\ next (scan beginScope x)=beginScope.
Proof.
 destruct (two_tick s protect) as [t [H T]]. rewrite H.
 destruct m as [[] [] []];cbv zeta;cbn [wrap stars deletion copies app bold italic strike Nat.add];rewrite ?append_nil;split;try discriminate.
 all: try solve [destruct t as [|x [|y t]];split;reflexivity].
 all: change (scan beginScope (96::t)) with (match readFence (96::t) with Some m=>view Open (pos (96::t) 0 0) (context [] (Some m) 0) | None=>view Prose (pos (96::t) 0 0) beginScope end).
 all: rewrite T;split;reflexivity.
Qed.

Lemma wrapped_edges m p s:exists c mid,wrap m (writeCode p s)=c::mid++[c] /\
 (c=96 \/ c=42 \/ c=126).
Proof.
 (* The edge proof is independent of the cell protection policy. *)
 unfold wrap,writeCode,fence. destruct m as [[] [] []];destruct (any _ _);
 cbn [deletion stars italic bold strike Nat.add FenceLexer.copies app];
 rewrite ?append_nil,?append_nil;rewrite ?app_assoc;repeat rewrite <-app_assoc.
 all:repeat match goal with
 | |- context [?p++?a::?b::?r]=>change (p++a::b::r) with (p++[a]++b::r);rewrite (app_assoc p [a] (b::r))
 end.
 all:repeat rewrite app_assoc.
 all:match goal with |- exists a b,?c::_= _ /\ _=>exists c end.
 all:assert (U:forall (a c:nat) (t:Text), (exists mid,t=mid++[c]) ->
       exists mid,a::t=mid++[c]) by (intros a c t [mid ->];now exists (a::mid)).
 all:match goal with |- exists b,?c::?t=_ /\ _=>
   assert (R:exists b,t=b++[c]) by (repeat apply U;eexists;reflexivity);
   destruct R as [b R];exists b;split;[now rewrite R|auto] end.
Qed.
