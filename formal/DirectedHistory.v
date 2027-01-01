(* Compare the compact C++ sibling command with an independent stack
   of full documents. Each full image includes the serialized root,
   provenance and directed selection, not just visible glyphs. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender NativeEdit Operations Rendering StringEditor Rank Balance
 Restriction FragmentState FragmentReplay HistorySelection RefHistoryProgram RefHistory
 SeriesProgram SeriesProjection SparseReplay.
Require TraceHistory SwitchMappingProgram.

Record Image:=image { rowsOf:Blocks; sideOf:Side }.
Definition ready i:=valid (rowsOf i) (cursorOf (sideOf i)).
Inductive Trail:Image->list HeadState->list Image->Prop:=
 | bottom current:ready current -> Trail current [] []
 | push current ops old real full:
   ready current -> TraceHistory.represents (rowsOf current) ops (rowsOf old) ->
   Trail old real full ->
   Trail current (savedSide ops (sideOf old)::real) (old::full).
Lemma live current ops snapshots: Trail current ops snapshots -> ready current.
Proof. intro H. now inversion H. Qed.
Lemma limit cap d ops full:Trail d ops full -> Trail d (firstn cap ops) (firstn cap full).
Proof. intro T. revert cap. induction T;intros [|k];cbn;constructor;auto. Qed.
Record Stacks (A:Type):=stacks { current:Image; past:list A; future:list A }.
Arguments stacks {A} _ _ _.
Arguments current {A} _.
Arguments past {A} _.
Arguments future {A} _.
Definition equivalent (s:Stacks HeadState) (t:Stacks Image):=
 current s=current t /\ Trail (current s) (past s) (past t) /\ Trail (current s) (future s) (future t).
Definition swap {A} (s:Stacks A):=stacks (current s) (future s) (past s).
Lemma flip s t:equivalent s t -> equivalent (swap s) (swap t).
Proof. unfold equivalent,swap;cbn;tauto. Qed.
Definition play cap permit (s:Stacks HeadState):=
 match moveSparse (rowsOf (current s)) (sideOf (current s)) permit (past s) (future s) with
 | None=>s
 | Some (bs,c,old,back)=>stacks (image bs c) old (firstn cap back) end.
Definition pop cap (s:Stacks Image):=
 match past s with
 | []=>s
 | old::tail=>stacks old tail (firstn cap (current s::future s)) end.
Theorem replay cap permit s t h rest:
 equivalent s t -> past s=h::rest ->
 orderedParts (length (rowsOf (current s))) 0 0 (parts h) permit=true ->
 equivalent (play cap permit s) (pop cap t).
Proof.
 intros [S [L R]] H G. unfold play,pop. rewrite H in L|-*.
 inversion L as [|d ops old real full V M T];subst.
 destruct old as [bs c]. cbn [rowsOf sideOf parts] in *. rewrite <-S.
 pose proof (live _ _ _ T) as Q. destruct M as [N [E Eq]].
 pose proof (proj1 (sparse_step _ _ c ops permit rest (future s) N G V
                    ltac:(rewrite Eq;exact Q))) as K.
 rewrite K,Eq. unfold equivalent. cbn [current past future]. split;[reflexivity|].
 split;[exact T|]. apply limit. constructor;[exact Q| |exact R].
 apply TraceHistory.inverse_edge. repeat split;assumption.
Qed.
Definition record cap (s:Stacks HeadState) schedule next:=
 let bs:=rowsOf (current s) in
 let saved:=savedSide (storeAll bs (windows schedule Old Final 0)) (sideOf (current s)) in
 stacks (image (applyDescending schedule 0 bs) next) (firstn cap (saved::past s)) [].
Definition snapshot cap (t:Stacks Image) next:=stacks next (firstn cap (current t::past t)) [].
Theorem new_branch cap s t schedule next:
 equivalent s t -> TraceHistory.transition (rowsOf (current s)) schedule ->
 ready (image (unitsAt Final schedule) next) ->
 equivalent (record cap s schedule next) (snapshot cap t (image (unitsAt Final schedule) next)) /\
 future (record cap s schedule next)=[].
Proof.
 intros [S [P _]] [H [N G]] V. unfold equivalent,record,snapshot. cbn [past current future].
 rewrite <-S,H. pose proof (installed_rows schedule []) as B.
 cbn [length app] in B. rewrite B. split;[|reflexivity].
 split;[reflexivity|]. split;[|constructor;exact V]. apply limit. constructor;[exact V| |exact P].
 cbn [rowsOf]. rewrite H. pose proof (actual_snapshot schedule Old Final []) as K.
 cbn [app length] in K. rewrite K. split;[destruct schedule;[contradiction|discriminate]|].
 split;[exact (plan_ready schedule Old Final 0 0 (@permissive Paragraph) G)|].
 exact (replay_exact schedule Old Final []).
Qed.
Definition extend {A} (s:Stacks A) next:=stacks next (past s) [].
Theorem grouped s t pre x y post h old oldSide tail sealed fresh next:
 equivalent s t -> rowsOf (current s)=pre++x::post ->
 past s=savedSide [span (atRank h) old (nextWidth h)] oldSide::tail ->
 splitAt h (length pre) true 1 1 sealed fresh false=false ->
 ready (image (pre++y::post) next) ->
 let after:=image (pre++y::post) next in equivalent (extend s after) (extend t after).
Proof.
 intros [_ [T _]] H B M V after.
 apply TraceHistory.merge_iff in M.
 destruct M as [_ [_ [I [_ [_ [_ [_ [_ [_ [_ [W _]]]]]]]]]]].
 rewrite I,W in B. rewrite B in T. unfold equivalent,extend. cbn [current past future].
 split;[reflexivity|]. split;[|constructor;exact V]. rewrite B.
 inversion T as [|? ? before ? full Live Edge Archive];subst.
 constructor;[exact V| |assumption].
 destruct Edge as [N [G J]]. split;[exact N|]. cbn [rowsOf after]. split.
 - rewrite H,length_app in G. rewrite length_app. exact G.
 - rewrite H in J. now rewrite TraceHistory.replace_one in J|-*.
Qed.
Lemma refused s h rest cap permit :past s=h::rest ->
 orderedParts (length (rowsOf (current s))) 0 0 (parts h) permit=false ->
 play cap permit s=s.
Proof.
 intros H N. unfold play. rewrite H. cbn [moveSparse].
 destruct (parts h) eqn:C;[discriminate|]. unfold attempt. now rewrite N.
Qed.
Inductive event:Stacks HeadState->Stacks Image->Stacks HeadState->Stacks Image->Prop:=
 | editing s t cap q next: TraceHistory.transition (rowsOf (current s)) q ->
     ready (image (unitsAt Final q) next) ->
     event s t (record cap s q next) (snapshot cap t (image (unitsAt Final q) next))
 | merging s t pre x y post h old oldSide tail sealed fresh next:
     rowsOf (current s)=pre++x::post ->
     past s=savedSide [span (atRank h) old (nextWidth h)] oldSide::tail ->
     splitAt h (length pre) true 1 1 sealed fresh false=false ->
     ready (image (pre++y::post) next) ->
     event s t (extend s (image (pre++y::post) next)) (extend t (image (pre++y::post) next))
 | undo s t cap permit cmd rest:past s=cmd::rest ->
    orderedParts (length (rowsOf (current s))) 0 0 (parts cmd) permit=true ->
    event s t (play cap permit s) (pop cap t)
 | redo s t cap permit cmd rest:future s=cmd::rest ->
    orderedParts (length (rowsOf (current s))) 0 0 (parts cmd) permit=true ->
    event s t (swap (play cap permit (swap s))) (swap (pop cap (swap t)))
 | decline s t cap permit cmd rest:past s=cmd::rest ->
    orderedParts (length (rowsOf (current s))) 0 0 (parts cmd) permit=false ->
    event s t (play cap permit s) t
 | declineRedo s t cap permit cmd rest:future s=cmd::rest ->
    orderedParts (length (rowsOf (current s))) 0 0 (parts cmd) permit=false ->
    event s t (swap (play cap permit (swap s))) t
 | trim s t a b:event s t
    (stacks (current s) (firstn a (past s)) (firstn b (future s)))
    (stacks (current t) (firstn a (past t)) (firstn b (future t))).
Theorem each s t u v : event s t u v -> equivalent s t -> equivalent u v.
Proof.
 intros E M. destruct E.
 - apply new_branch;assumption.
 - eapply grouped;eauto.
 - eapply replay;eauto.
 - apply flip. eapply replay;[apply flip,M|exact H|exact H0].
 - rewrite (refused s cmd rest cap permit H H0). exact M.
 - rewrite (refused (swap s) cmd rest cap permit H H0). destruct s. exact M.
 - destruct M as [C [P F]]. split;[exact C|]. split;apply limit;assumption.
Qed.
Inductive events:Stacks HeadState->Stacks Image->Stacks HeadState->Stacks Image->Prop:=
 | nilEvents s t:events s t s t
 | more s t u v x y:event s t u v -> events u v x y -> events s t x y.
Theorem history s t u v:events s t u v -> equivalent s t -> equivalent u v.
Proof. intro E. induction E;[auto|]. intro M. apply IHE. eapply each;eauto. Qed.
Theorem from_open start u v: ready start ->
 events (stacks start [] []) (stacks start [] []) u v ->
 current u=current v /\
 Trail (current u) (past u) (past v) /\ Trail (current u) (future u) (future v) /\
 forall last l r,
 let img:=current u in let bs:=rowsOf img in let s:=sideOf img in
 let '(a,p):=cursorOf (install bs s) in
 let shown:=SwitchMappingProgram.orderedRange a p last l r in
 SwitchMappingProgram.orderedRange (fst shown) (snd shown) (lastUnit bs) (Some a) (Some p)=cursorOf (sideOf (current v)).
Proof.
 intros V T. destruct (history _ _ _ _ T ltac:(split;[reflexivity|split;constructor;exact V])) as [C [P F]].
 split;[exact C|]. split;[exact P|]. split;[exact F|].
 intros last l r. rewrite <-C. apply switch_after_restore. exact (live _ _ _ P).
Qed.
Print Assumptions new_branch.
Print Assumptions grouped.
Print Assumptions from_open.
