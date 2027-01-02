(* For an admitted state the concrete parser cannot be in a pending or
   malformed state. This direction does not require the entire stored
   spelling to be the canonical output of any chosen input. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Native NativeEdit Rendering StringEditor Rank
 Balance Selection Restriction Damage ScopeBoundaries OwnerVersions
 HistoryPublication SessionHistory ObservedSession OwnerSurface.
Require Typography AuthorityTrace SemanticProjection RootCoherence OwnerSequence CapturedRows
 ClipboardOrigin OwnerCells OwnerRows OwnerSpacing SourceMarkup RowIntervals.

Definition fixed refs themeOf (survey:nat->Observation) n s :=
 let t:=themeOf (mode (survey n)) in
 let actual:=map (ClipboardOrigin.packetRow (dictionary (survey n))) (blocks s) in
 let d:=OwnerSurface.reader refs themeOf (mode (survey n)) (raw (doc s)) in
 Typography.agreement (dictionary (survey n)) (AuthorityTrace.attributes d)
   (blocks s) (AuthorityTrace.rows d) /\
 exists items,OwnerSequence.decode refs (raw (doc s))=OwnerSequence.Done items /\
   actual=map (packet t) (layout t items) /\
   OwnerCells.delivered t items actual /\ OwnerRows.delivery t items actual /\
   forall spaced,raw (doc s)=OwnerSpacing.encode spaced ->
     items=OwnerSpacing.content spaced.
Theorem materialized p refs themeOf survey n s:
 AuthorityTrace.consistent p (OwnerSurface.reader refs themeOf) survey n s ->
 fixed refs themeOf survey n s.
Proof.
 intro C. pose proof (proj1 (ClipboardOrigin.feed _ _ _ _ _ C)) as F.
 destruct C as [T [A [N [_ [_ Measures]]]]]. cbn zeta in F.
 unfold fixed. cbv zeta. split.
 { exact (Typography.same_inputs _ _ _ _ _ p (Measures (mode (survey n)))). }
 unfold AuthorityTrace.opened,OwnerSurface.reader in A,F. cbv zeta in F,A.

 destruct (OwnerSequence.decode _ _) as [items| | | |] eqn:D.
 { exists items. split;[reflexivity|].
   rewrite F. rewrite (numbered (themeOf (mode (survey n))) (layout (themeOf (mode (survey n))) items) [])
     || idtac.
   assert (G:map (ClipboardOrigin.packetRow
     (AuthorityTrace.attributes (page (themeOf (mode (survey n))) items)))
      (AuthorityTrace.rows (page (themeOf (mode (survey n))) items))=
     map (packet (themeOf (mode (survey n)))) (layout (themeOf (mode (survey n))) items)).
   { exact (numbered _ _ []). }
   rewrite G. split;[reflexivity|]. split;[now apply OwnerCells.same_cells|].
   split;[now apply OwnerRows.same_selection|].
   intros spaced E. rewrite E,OwnerSpacing.round_trip in D. now injection D. }
 all:exfalso;apply N;unfold seen,surface in *;destruct (blocks s);[reflexivity|discriminate F].
Qed.
Print Assumptions materialized.

Definition all_versions p limit cap ceiling refs themeOf survey start events final:=
 fixed refs themeOf survey (length events) final /\
 forall pre a post,events=pre++a::post ->
   exists s u,Steps p limit cap ceiling start pre s /\ project p ceiling s a=Some u /\
     Steps p limit cap ceiling u post final /\
     fixed refs themeOf survey (length pre) s /\
     fixed refs themeOf survey (S (length pre)) u.
Theorem every p limit cap ceiling refs themeOf survey start events final base:
 AuthorityTrace.boundVersions p limit cap ceiling (OwnerSurface.reader refs themeOf) survey base start events final ->
 all_versions p limit cap ceiling refs themeOf survey start events final.
Proof.
 intros [_ [R E]]. split;[exact (materialized _ _ _ _ _ _ R)|].
 intros pre a post H. destruct (E _ _ _ H) as [s [u [P [J [T [X [Y _]]]]]]].
 exists s,u. split;[exact P|]. split;[exact J|]. split;[exact T|].
 split;[exact (materialized _ _ _ _ _ _ X)|exact (materialized _ _ _ _ _ _ Y)].
Qed.
