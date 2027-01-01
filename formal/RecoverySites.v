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
Print Assumptions visible_sites.
Print Assumptions hidden_sites.

Require OwnerPath PageProvenance PageSearch PageRegroup KeptRuns QtOwnership.
Definition stream (xs:list GapBinding.retained):=
 map (fun u=>OwnerPath.kept (destination (fst u)) (original (fst u)) (width (fst u))) xs.
Lemma first_unit a b k tail : 0<k ->
 PageSplice.owns (OwnerPath.kept b a k::tail) b a.
Proof.
 intro L. left. exists 0. cbn [OwnerPath.live OwnerPath.original OwnerPath.width].
 now rewrite <-!plus_n_O.
Qed.
Lemma final_unit a b k tail : 0<k ->
 exists i x,PageSplice.owns (OwnerPath.kept b a k::tail) i x /\ S i=b+k /\ S x=a+k.
Proof.
 destruct k as [|k];[intro E;inversion E|]. intro L.
 exists (b+k),(a+k). split;[left;exists k;cbn;auto|]. now rewrite <-!plus_n_Sm.
Qed.
Lemma page_order n m xs: forall a b,
 PageSearch.ranges b m (stream xs) ->PageProvenance.monotone (stream xs) ->
 (forall i o,PageSplice.owns (stream xs) i o->a<=o /\ o<n) ->a<=n ->
 KeptRuns.corresponds n m a b (map fst xs).
Proof.
 induction xs as [|[[x y k] note] t IH];intros a b V O H A;[exact (conj A V)|].
 destruct V as [B [W T]].
 pose proof (first_unit x y k (stream t) W) as F.
 destruct (final_unit x y k (stream t) W) as [i [z [J [Y X]]]].
 assert (K:x+k<=n) by (rewrite <-X;exact (proj2 (H _ _ J))).
 assert (U:y+k<=m).
 { exact (PageSearch.endpoint T). }
 split;[exact (proj1 (H _ _ F))|]. split;[exact B|]. split;[exact K|].
 split;[exact U|]. apply IH;[exact T| | |exact K].
 - intros j u l v M N. exact (O j u l v (or_intror M) (or_intror N)).
 - intros j u M. split;[|exact (proj2 (H j u (or_intror M)))].
   rewrite <-X. pose proof (PageProvenance.after_boundary _ _ _ _ _ T M) as L.
   change (y+k<=j) in L. rewrite <-Y in L.
   destruct (Nat.leb u z) eqn:C;[|now apply PageSplice.opposite].
   apply le_bool in C. apply (proj2 (O j u i z (or_intror M) J)) in C.
   exfalso. exact (PageSplice.separate L C).
Qed.

Lemma construct len n m xs:forall x y,
 KeptRuns.corresponds n m x y (map fst xs) ->
 exists result,sites len n m x y xs=Some result.
Proof.
 induction xs as [|[[a b k] note] t IH];intros x y K;[eexists;reflexivity|].
 destruct K as [A [B [L [R T]]]]. destruct (IH _ _ T) as [rest E].
 cbn [sites original destination width] in *.
 rewrite (@KeptRuns.in_grant _ _ _ _ A L),(@KeptRuns.in_grant _ _ _ _ B R),E.
 eexists. reflexivity.
Qed.
Definition edited n m xs:=PageSplice.Edits n (PageProvenance.origin n) m (stream xs).
Theorem from_pages len n m xs :edited n m xs ->
 exists result,sites len n m 0 0 xs=Some result.
Proof.
 intro E. destruct (PageProvenance.every_edit _ _ _ E) as [O [T M]].
 exact (construct len n m xs 0 0 (page_order n m xs 0 0 T O (fun i o U=>conj (le_0_n o) (M _ _ U)) (le_0_n n))).
Qed.
Theorem complete_issuance source v xs :
 edited (length (ReceiptProgram.baseline v)) (ReceiptProgram.covered v) xs ->
 NoteOrder.History source (hidden xs) ->
 exists result,
   sites (length source) (length (ReceiptProgram.baseline v)) (ReceiptProgram.covered v) 0 0 xs=Some result /\
   emitted result=hidden xs /\
   (forall d,member (Region d) result <->
       isGap v (observed xs) 0 0 (oldFirst d) (oldLimit d) (newFirst d) (newLimit d) /\ necessary d).
Proof.
 intros E H. destruct (from_pages (length source) _ _ _ E) as [r R].
 exists r. split;[exact R|]. split.
 - exact (hidden_sites _ _ _ _ _ _ _ (annotation_order _ _ _ (NoteOrder.every_note _ _ H)) R).
 - exact (visible_sites _ v xs 0 0 r (le_0_n _) (le_0_n _) R).
Qed.
Print Assumptions complete_issuance.
