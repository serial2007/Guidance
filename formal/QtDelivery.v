(* The prepared spelling has no publication rights until the actual
   delivery on the same immutable root supplies the same units. Extra
   witnessed changes force the ordinary native path even for equal text. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender NativeEdit Native Operations StringEditor Damage Rank
 Balance GridHistory IndexedRows Notice PlanProgram QtSliceProgram QtSlices
 DeliveryProgram NotificationFrame QtCollateral RefHistory.
Set Implicit Arguments.

Lemma observed_payload x y :
 payloadEqual x y=true <-> exists s,x=Some s /\ y=Some s.
Proof.
 destruct x as [a|],y as [b|];cbn [payloadEqual];
 try solve [split;[discriminate|intros [? [? ?]];discriminate]].
 destruct (sameText a b);[subst;split;eauto|].
 split;[discriminate|intros [? [? ?]];congruence].
Qed.
Theorem matching share actual expected n m delivered planned :
 matchesPlan share actual expected n m delivered planned=true <->
 share=true /\ actual=expected /\ n=m /\
 exists s,delivered=Some s /\ planned=Some s.
Proof.
 unfold matchesPlan. split.
 - destruct (orb _ _) eqn:R;[discriminate|].
   intro G. apply observed_payload in G.
   repeat match goal with H:orb _ _=false|-_=>apply discard in H as [? ?] end.
   repeat match goal with H:negb _=false|-_=>apply kept in H end.
   repeat match goal with H:Nat.eqb _ _=true|-_=>apply eqb_true in H end.
   destruct actual,expected;cbn [PlanProgram.position PlanProgram.removed PlanProgram.added] in *;subst. auto.
 - intros [-> [-> [-> H]]]. rewrite !self_equal. apply observed_payload,H.
Qed.
Theorem adopt_iff offered received authored isolated owner epoch shape candidate :
 acceptDraft offered received authored isolated owner epoch shape candidate=true <->
 offered=true /\ received=true /\ authored=true /\ isolated=true /\ owner=true /\
 epoch=true /\ shape=true /\ candidate=true.
Proof. unfold acceptDraft. split.
 - intro E. repeat match goal with H:andb _ _=true|-_=>apply andb_iff in H as [? ?] end. tauto.
 - intros [-> [-> [-> [-> [-> [-> [-> ->]]]]]]]. reflexivity. Qed.

Record Root := root {node:nat;shift:nat;terminal:bool;terminalNote:nat}.
Definition shared a b :=
 sameRoot (Nat.eqb (node a) (node b)) (Nat.eqb (shift a) (shift b))
          (if terminal a then terminal b else negb (terminal b))
          (Nat.eqb (terminalNote a) (terminalNote b)).
Lemma same_snapshot a b : shared a b=true <-> a=b.
Proof.
 destruct a as [u v t m],b as [x y w n]. unfold shared,sameRoot.
 cbn [node shift terminal terminalNote]. split.
 - intros H. apply andb_iff in H as [H M]. apply eqb_true in M.
   apply andb_iff in H as [H C]. apply andb_iff in H as [U V].
   apply eqb_true in U,V. subst. now destruct t,w.
 - intro H. injection H as A B C D. subst. rewrite !self_equal. now destruct w.
Qed.
Record Offer := staged {
 basis:Root; receiver:nat; generation:nat; beforeSize:nat;
 intended:Receipt; nextSize:nat; prepared:option Text
}.
Record Observation := seen {
 previous:Root; destination:nat; epoch:nat; editing:bool; collateral:bool;
 actual:Receipt; resulting:nat; payload:option Text
}.
Definition approve limit plan event pos removed added :=
 acceptDraft true true (editing event) (negb (collateral event))
   (Nat.eqb (receiver plan) (destination event))
   (Nat.eqb (generation plan) (epoch event))
   (acknowledge limit (beforeSize plan) (resulting event) (intended plan) pos removed added)
   (matchesPlan (shared (previous event) (basis plan)) (actual event) (intended plan)
     (resulting event) (nextSize plan) (payload event) (prepared plan)).
Theorem accepted_exact limit offer e pos n k :
 approve limit offer e pos n k=true ->
 editing e=true /\ collateral e=false /\ receiver offer=destination e /\
 generation offer=epoch e /\ previous e=basis offer /\
 actual e=intended offer /\ resulting e=nextSize offer /\
 exists s,payload e=Some s /\ prepared offer=Some s.
Proof.
 unfold approve. intro H. apply adopt_iff in H.
 destruct H as [_ [_ [A [B [C [D [_ E]]]]]]].
 apply eqb_true in C,D. apply matching in E. destruct E as [P V].
 apply same_snapshot in P. destruct (collateral e);cbn in B;intuition discriminate.
Qed.
Definition chooseValue limit offer e pos n k :=
 if approve limit offer e pos n k then prepared offer else payload e.
Theorem never_substitute limit offer e pos n k :
 chooseValue limit offer e pos n k=payload e.
Proof.
 unfold chooseValue. destruct (approve _ _ _ _ _ _) eqn:H;[|reflexivity].
 apply accepted_exact in H. destruct H as [_ [_ [_ [_ [_ [_ [_ [s [X Y]]]]]]]]]. congruence.
Qed.

(* Scope exit discards an unused offer. Exchange at callback entry
   consumes it even if ownership, range or value do not match. *)
Definition Event := (Observation*nat*nat*nat)%type.
Definition eventValue limit (pending:option Offer) (input:Event) :=
 let '(e,pos,n,k):=input in
 match pending with
 | None=>payload e
 | Some plan=>chooseValue limit plan e pos n k end.
Fixpoint sequence limit pending (events:list Event) : list (option Text) :=
 match events with
 | []=>[]
 | e::tail=>eventValue limit pending e::sequence limit None tail end.
Theorem arbitrary_signals limit events : forall pending,
 sequence limit pending events=map (fun e=>payload (fst (fst (fst e)))) events.
Proof.
 induction events as [|[[[e pos] n] k] rest IH];intro pending;[reflexivity|].
 cbn [sequence map fst eventValue]. rewrite IH.
 destruct pending;[now rewrite never_substitute|reflexivity].
Qed.
Theorem same_length_is_insufficient limit offer e p n k s t :
 prepared offer=Some s -> payload e=Some t -> length s=length t -> s<>t ->
 approve limit offer e p n k=false.
Proof.
 intros S T _ N. destruct (approve _ _ _ _ _ _) eqn:E;[|reflexivity].
 apply accepted_exact in E. destruct E as [_ [_ [_ [_ [_ [_ [_ [? [? ?]]]]]]]]]. congruence.
Qed.
Print Assumptions accepted_exact.
Print Assumptions arbitrary_signals.
Print Assumptions same_length_is_insufficient.
