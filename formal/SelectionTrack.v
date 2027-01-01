(* A passive range may change the logical endpoints but cannot grant
   viewport motion. Native actions may try an arbitrary pair of values.
   Ranges and Qt's delivery of events are observations. *)
From Corelib Require Import Lists.ListDef.
Require Import SelectionTrackProgram.

Lemma minimum value limit : value<=limit -> Nat.min value limit=value.
Proof.
 revert limit. induction value as [|x IH];intros [|y] H;try reflexivity;[inversion H|].
 cbn. f_equal. exact (IH y (le_S_n _ _ H)).
Qed.

Definition fits (xy limits:Track) :=
 fst xy<=fst limits /\ snd xy<=snd limits.
Lemma restore limits start : fits start limits -> clamp limits start=start.
Proof.
 destruct limits as [w h],start as [x y]. intros [X Y].
 unfold clamp. rewrite (minimum _ _ X),(minimum _ _ Y). reflexivity.
Qed.

(* Independently of residency, interrupted layout, current measurement,
   or whether a host is plain or rich, the selection is installed once
   while the two tracks are held. A foreign target is skipped. *)
Theorem passive_selection held g :
 prepare held true true false g=false /\
 install held true true g=Held /\ install held false true g=Skip.
Proof. now destruct held. Qed.
Theorem explicit_reveal held valid g :
 prepare held valid true true g=prepare held valid false true g.
Proof. reflexivity. Qed.

Theorem pointer_admission move buttons button west east north south :
 let left:=if move:bool then buttons else button in
 pointer move buttons button west east north south=Held <->
 left=true /\ west=true /\ east=true /\ north=true /\ south=true.
Proof.
 cbn zeta. unfold pointer,inside,holdPointer.
 destruct (if move then buttons else button),west,east,north,south;
  cbn;split;intuition discriminate.
Qed.
Theorem edge_drag west east north south limits start attempt :
 inside west east north south=false ->
 finish (pointer true true false west east north south) limits start attempt=attempt.
Proof. intro H. unfold pointer. rewrite H. reflexivity. Qed.

Theorem deferred_popup requested room dragging held busy pending :
 popup requested room true dragging held busy pending=false /\
 popup requested room false true held busy pending=false /\
 popup requested room false false true busy pending=false.
Proof. now destruct requested,room. Qed.

(* One gesture can emit multiple native moves, release-time corrections,
   delayed dictionary placements and selection changes in either order.
   Explicit seeks, edge drags and changes to the scroll range are outside
   this invariant. They cannot be turned into a passive scope silently. *)
Inductive Change :=
 | Select (held valid:bool) (layout:Geometry)
 | Pointer (move buttons button west east north south:bool)
 | Panel (requested room selected dragging held busy pending:bool).
Definition route e :=
 match e with
 | Select held valid g=>install held valid true g
 | Pointer move buttons button w e n s=>pointer move buttons button w e n s
 | Panel req room sel drag held busy pending=>
    if popup req room sel drag held busy pending then Native else Skip
 end.
Definition passive e :=
 match e with
 | Select _ _ _=>True
 | Pointer move buttons button w e n s=>
   (if move then buttons else button)=true /\ w=true /\ e=true /\ n=true /\ s=true
 | Panel _ _ sel drag held _ _=>sel=true \/ drag=true \/ held=true
 end.
Lemma quiet_step e limits start attempt : passive e -> fits start limits ->
 finish (route e) limits start attempt=start.
Proof.
 intros P F. destruct e as [held valid g|move buttons button w e n s|r a sel drag held busy pending].
 - cbn [route]. destruct (passive_selection held g) as [_ [Y N]].
   destruct valid;[rewrite Y;apply restore;exact F|now rewrite N].
 - cbn [route]. rewrite (proj2 (pointer_admission move buttons button w e n s) P).
   apply restore;exact F.
 - cbn [route]. destruct P as [->|[->| ->]].
   + now destruct r,a.
   + now destruct r,a,sel.
   + now destruct r,a,sel,drag.
Qed.
Fixpoint replay (start:Track) (events:list (Change*Track*Track)) :=
 match events with
 | nil=>start
 | cons (e,limits,attempt) tail=>replay (finish (route e) limits start attempt) tail
 end.
Fixpoint permitted start (events:list (Change*Track*Track)) : Prop :=
 match events with
 | nil=>True
 | cons (e,limits,_) tail=>passive e /\ fits start limits /\ permitted start tail
 end.
Theorem selection_keeps_view start events :
 permitted start events -> replay start events=start.
Proof.
 induction events as [|[[e limits] attempt] tail IH];[reflexivity|].
 intros [P [F T]]. cbn [replay]. rewrite quiet_step by assumption. exact (IH T).
Qed.
Print Assumptions selection_keeps_view.
Print Assumptions explicit_reveal.
Print Assumptions edge_drag.
