(* Multiple undos, then redos, starting anywhere in a directed history.
   The compact machine must recover the original image even when the
   reverse stack discards its older, unrelated suffix at every push. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender NativeEdit Operations Rendering StringEditor Rank Balance
 Restriction FragmentState FragmentReplay HistorySelection RefHistoryProgram RefHistory
 SeriesProgram SeriesProjection SparseReplay DirectedHistory.
Require TraceHistory PageSplice.
Definition step cap:=play cap (@permissive Paragraph).
Lemma replayable s t cap :
 equivalent s t ->equivalent (step cap s) (pop cap t).
Proof.
 intro E. destruct E as [K [P F]]. destruct s as [c stack f],t as [d past_ future_].
 cbn [current past future] in *. subst d. inversion P;subst.
 - unfold step,play,pop. cbn [past moveSparse]. split;[reflexivity|auto].
 - unfold step. eapply replay;[split;[reflexivity|split;eassumption]|reflexivity|].
   match goal with H:TraceHistory.represents _ _ _|-_=>exact (proj1 (proj2 H)) end.
Qed.
Fixpoint walk {A:Type} (f:A->A) n s:=
 match n with 0=>s | S k=>walk f k (f s) end.
Theorem replay_prefix n cap:forall s t,equivalent s t ->
 equivalent (walk (step cap) n s) (walk (pop cap) n t).
Proof.
 induction n;intros s t E;[exact E|]. apply IHn,replayable,E.
Qed.
Fixpoint focus n (v:Image) (xs:list Image) :=
 match n,xs with
 | S k,h::t=>focus k h t
 | _,_=>v end.
Lemma focus_bounded n cap: n<=cap -> forall v xs,focus n v (firstn cap xs)=focus n v xs.
Proof.
 revert cap. induction n;intros [|cap] V v [|x xs];try reflexivity;try solve [inversion V].
 apply IHn. now apply le_S_n.
Qed.
Lemma pop_focus cap n : forall s,
 current (walk (pop cap) n s)=focus n (current s) (past s).
Proof.
 induction n;intros [d [|x t] q];[reflexivity|reflexivity| |];
   cbn [walk];rewrite IHn;[destruct n;reflexivity|reflexivity].
Qed.
Lemma reverse_rank cap n:forall s i,n<=length (past s) ->n+i<=cap ->
 let target:=walk (pop cap) n s in
 focus (n+i) (current target) (future target)=focus i (current s) (future s).
Proof.
 induction n;intros [d [|h t] q] i B C target;try reflexivity;try solve [inversion B].
 change (S n<=S (length t)) in B.
 change (focus (S n+i) (current (walk (pop cap) n (stacks h t (firstn cap (d::q)))))
   (future (walk (pop cap) n (stacks h t (firstn cap (d::q)))))=focus i d q).
 replace (S n+i) with (n+S i) by now rewrite <-plus_n_Sm.
 rewrite (IHn (stacks h t (firstn cap (d::q))) (S i) (le_S_n _ _ B) ltac:(now rewrite <-plus_n_Sm)).
 cbn [current future]. rewrite focus_bounded;[reflexivity|].
 eapply trans;[|exact C]. apply le_n_S. rewrite comm. apply Rank.plus_left.
Qed.
Theorem restore_image cap revCap n s t :
 equivalent s t -> n<=length (past t) -> n<=cap ->
 let old:=walk (step cap) n s in
 let back:=swap (walk (step revCap) n (swap old)) in
 current back=current s /\ ready (current back).
Proof.
 intros E L N old back.
 pose proof (replay_prefix n cap _ _ E) as Q. fold old in Q.
 destruct (replay_prefix n revCap _ _ (flip _ _ Q)) as [K [P _]].
 unfold back. cbn [swap current]. split;[|exact (live _ _ _ P)].
 rewrite K,pop_focus. cbn [swap current past].
 pose proof (reverse_rank cap n t 0 L ltac:(now rewrite <-plus_n_O)) as F.
 cbv zeta in F. rewrite <-plus_n_O in F. rewrite F. symmetry. exact (proj1 E).
Qed.
Print Assumptions restore_image.

Lemma depth d real spec:Trail d real spec ->length real=length spec.
Proof. intro T. induction T;cbn [length];congruence. Qed.
Definition orient {A} undo (s:Stacks A):=if undo:bool then s else swap s.
Definition cycle undo cap revCap n s :=
 let first:=orient undo s in
 let turn:=walk (step cap) n first in
 current (walk (step revCap) n (swap turn)).
Theorem any_boundary start s t undo cap revCap n :
 ready start ->
 events (stacks start [] []) (stacks start [] []) s t ->
 n<=length (past (orient undo s)) ->n<=cap ->
 let result:=cycle undo cap revCap n s in
 result=current t /\
 tape (rowsOf result)=tape (rowsOf (current t)) /\
 versionOf (sideOf result)=versionOf (sideOf (current t)) /\
 originOf (sideOf result)=originOf (sideOf (current t)) /\
 cursorOf (sideOf result)=cursorOf (sideOf (current t)) /\
 restorePoint (rowsOf result) (cursorOf (sideOf result))=cursorOf (sideOf (current t)).
Proof.
 intros R E N C result.
 destruct (from_open start s t R E) as [K [P [F _]]].
 assert (M:equivalent (orient undo s) (orient undo t)).
 { assert (Q:equivalent s t) by exact (conj K (conj P F)).
   destruct undo;[exact Q|exact (flip _ _ Q)]. }
 rewrite (depth _ _ _ (proj1 (proj2 M))) in N.
 destruct (restore_image cap revCap n _ _ M N C) as [D V].
 change (result=current (orient undo s)) in D. change (ready result) in V.
 assert (B:result=current t) by (rewrite D;destruct undo;exact K).
 rewrite (placed _ _ V),B. repeat split.
Qed.
Print Assumptions any_boundary.
