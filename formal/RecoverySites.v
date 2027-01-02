(* Visible callbacks and hidden annotations are both issued from the
   same ordered origin stream. The live serializer supplies neither the
   number of callbacks nor their coordinates. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Kernel Native NativeEdit Operations Rendering StringEditor
 Rank Balance Selection Restriction Damage Origins GapBinding ReceiptSelection.
Require NoteOrder PageSplice NoteProgram ReceiptProgram QtSlices.

Definition observed (runs:list GapBinding.retained) :=
 map (fun r=>(fst r,match snd r with None=>false|Some _=>true end)) runs.
Definition necessary d:=oldFirst d<oldLimit d \/ newFirst d<newLimit d.
Lemma issue_iff x z y q d rest :
 x<=z -> y<=q ->
 (member (Region d) (issue x z y q rest) <->
  (d=delta x z y q /\ necessary d) \/ member (Region d) rest).
Proof.
 intros A B. unfold issue. destruct (andb _ _) eqn:E.
 - apply andb_iff in E as [P Q]. apply eqb_true in P,Q. subst z q.
   split;[auto|]. intros [[-> H]|K];[|exact K].
   destruct H as [H|H];exact (False_rect _ (Bridge.no_cycle H)).
 - cbn [member]. split.
   + intros [F|M];[|auto]. injection F as ->. left. split;[reflexivity|].
     unfold necessary. cbn [oldFirst oldLimit newFirst newLimit].
     destruct (Nat.leb z x) eqn:L.
     * apply le_bool in L. pose proof (both_way A L) as T. subst z.
       rewrite self_equal in E. destruct (Nat.leb q y) eqn:R.
       -- apply le_bool in R. pose proof (both_way B R) as T. subst q. now rewrite self_equal in E.
       -- right. now apply PageSplice.opposite.
     * left. now apply PageSplice.opposite.
   + intros [[-> _]|M];auto.
Qed.
Lemma annotation_distinct len note rest d :
 member (Region d) (annotate len note rest) <->member (Region d) rest.
Proof.
 destruct note as [n|];[|reflexivity]. unfold annotate.
 destruct (Nat.leb _ _);[cbn;intuition discriminate|reflexivity].
Qed.

Theorem visible_sites len v runs :forall x y result,
 x<=length (ReceiptProgram.baseline v) ->y<=ReceiptProgram.covered v ->
 sites len (length (ReceiptProgram.baseline v)) (ReceiptProgram.covered v) x y runs=Some result ->
 forall d,member (Region d) result <->
 (isGap v (observed runs) x y (oldFirst d) (oldLimit d) (newFirst d) (newLimit d) /\ necessary d).
Proof.
 induction runs as [|[r note] rest IH];intros x y result X Y P [a z p q].
 - cbn [sites] in P. injection P as <-. rewrite issue_iff by assumption.
   cbn [observed map isGap oldFirst oldLimit newFirst newLimit member].
   split;[intros [[D K]|F];[injection D;auto 8|contradiction]|].
   intros [[-> [-> [-> ->]]] K]. auto.
 - cbn [sites] in P. destruct (andb _ _) eqn:A;[|discriminate].
   destruct (sites _ _ _ _ _ _) as [t|] eqn:T;[|discriminate].
   injection P as <-. apply andb_iff in A as [L R].
   apply grant_inside in L as [U [G H]]. apply grant_inside in R as [V [M N]].
   apply le_bool in U,V. rewrite issue_iff by assumption. rewrite annotation_distinct.
   rewrite (IH _ _ _ (proj2 (le_bool _ _) (add_within _ _ _ G H))
           (proj2 (le_bool _ _) (add_within _ _ _ M N)) T).
   cbn [observed map isGap fst snd oldFirst oldLimit newFirst newLimit].
   split.
   + intros [[D K]|[W K]];[injection D;auto 9|auto].
   + intros [[[-> [-> [-> ->]]]|W] K];auto.
Qed.

Fixpoint hidden (rs:list GapBinding.retained) :=
 match rs with []=>[]|(_,None)::t=>hidden t|(_,Some h)::t=>h::hidden t end.
Fixpoint emitted (inputs:list InputSite) :=
 match inputs with []=>[]|Region _::t=>emitted t|Annotation n::t=>n::emitted t end.
Fixpoint fits len notes :=
 match notes with []=>True |h::t=>NoteProgram.past h<=len /\ fits len t end.
Lemma annotation_order source floor notes :
 NoteOrder.ordered source floor notes ->fits (length source) notes.
Proof.
 revert floor. induction notes;intros floor H;[exact I|].
 destruct H as [_ [_ [Z [_ [_ T]]]]]. split;auto. exact (IHnotes _ T).
Qed.
Theorem hidden_sites len n m runs :forall x y result,
 fits len (hidden runs) ->
 sites len n m x y runs=Some result ->emitted result=hidden runs.
Proof.
 induction runs as [|[r note] rest IH];intros x y result H P.
 - cbn [sites] in P. injection P as <-. unfold issue. now destruct (andb _ _).
 - cbn [sites] in P. destruct (andb _ _) in P;[|discriminate].
   destruct (sites _ _ _ _ _ _) as [t|] eqn:T;[|discriminate]. injection P as <-.
   assert (E:forall l,emitted (issue x (original r) y (destination r) l)=emitted l)
      by (intro l;unfold issue;now destruct (andb _ _)).
   rewrite E. destruct note as [h|];[|exact (IH _ _ _ H T)].
   destruct H as [L K]. cbn [annotate hidden]. rewrite (proj1 (le_bool _ _) L).
   cbn [emitted]. now rewrite (IH _ _ _ K T).
Qed.

Require OwnerPath PageProvenance PageSearch PageRegroup KeptRuns QtOwnership.
Definition stream (xs:list GapBinding.retained):=
 map (fun u=>OwnerPath.kept (destination (fst u)) (original (fst u)) (width (fst u))) xs.

Definition edited n m xs:=PageSplice.Edits n (PageProvenance.origin n) m (stream xs).
