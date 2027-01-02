(* Negative results about the scope of IntentTrace.from_open. These are
   universal consequences of the existing definitions. No Qt samples,
   scripted operations, or trust in a widget are needed. They must change
   when the corresponding gaps in the specification are closed. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Native NativeEdit Rendering StringEditor
 Rank Balance Selection Restriction Damage ScopeBoundaries OwnerVersions
 HistoryPublication SessionHistory ObservedSession OwnerSurface.
Require OwnerRead OwnerSequence OwnerRows ClipboardOrigin CapturedRows
 SemanticProgram IntentTrace IntentTape AuthorityTrace RootCoherence
 SemanticProjection TablePayload TableDocument AuthoredFormat RowIntervals Kernel.

(* A cut granted to a new paragraph may be empty. The replay comparison
   in this local theorem only concerns reuse of the OLD source. *)
Theorem blank_wire_unconstrained cap pre post live parse wire :
 length (pre++post)<=cap ->length (pre++wire++post)<=cap ->
 seam (pre++post) (length pre)=true ->
 SemanticProgram.finish cap pre [] post wire live parse=Some (pre++wire++post).
Proof.
 intros B N S. assert (Z:seam (pre++post) (length pre+0)=true) by now rewrite <-plus_n_O.
 exact (proj1 (SemanticProjection.local_write cap pre [] post wire live parse
      (or_introl eq_refl) B N S Z)).
Qed.
Theorem blank_may_drop_structure cap pre post live parse :
 length (pre++post)<=cap -> seam (pre++post) (length pre)=true ->
 map SemanticProjection.signature live<>map SemanticProjection.signature (parse []) ->
 SemanticProgram.finish cap pre [] post [] live parse=Some (pre++post) /\
 map SemanticProjection.signature live<>map SemanticProjection.signature (parse []).
Proof.
 intros B S D. split;[exact (blank_wire_unconstrained cap pre post live parse [] B B S)|exact D].
Qed.

Require GapRoute RecoveryWindow StructuralProgram ObjectDelivery.
(* The semantic comparator itself DOES see missing frames when given
   distinct observations. It cannot recover a grid lost before both
   observations were made. *)
Theorem missing_grid_rejected mode live opened g tail :
 SemanticProjection.frames live=g::tail ->
 SemanticProjection.frames opened=[] ->
 SemanticProjection.nativeGate mode live opened=false.
Proof.
 intros L R. destruct (SemanticProjection.nativeGate _ _ _) eqn:G;[|reflexivity].
 apply SemanticProjection.native_gate_iff in G as [_ [_ [_ [_ [_ F]]]]].
 rewrite L,R in F. discriminate.
Qed.

Print Assumptions missing_grid_rejected.

Require OwnerOffer OwnerCells ClipboardPolicyProgram.
(* The incoming HTML theorem is conditional on observational equality.
   In particular loss of a cell address makes the premise unavailable.
   Frame descriptors are now compared separately. *)
Definition addresses d :=
 map (fun r=>SemanticProgram.cell (fst r)) (OwnerOffer.stream d).
Theorem dropped_address_outside_offer p sites other html candidate :
 addresses html<>addresses candidate ->
 ~OwnerOffer.comparable p sites other html candidate.
Proof.
 intros D A. apply D. unfold addresses.
 now rewrite (proj2 (OwnerOffer.alternatives _ _ _ _ _ A)).
Qed.
(* This is a one-way guarantee about tables already present in the
   decoder output. It cannot establish their existence from an input. *)
Definition no_grid (items:list OwnerSequence.Decoded):Prop :=
 forall before g after,items<>before++OwnerSequence.Table g::after.
Theorem no_grid_no_cell_obligation t items :
 no_grid items ->forall actual,OwnerCells.delivered t items actual.
Proof.
 intros N actual prefix g suffix above left x right below E.
 exact (False_ind _ (N prefix g suffix E)).
Qed.
Print Assumptions dropped_address_outside_offer.
Print Assumptions no_grid_no_cell_obligation.

Require WebMaterial WebFormulaProgram SeamReparse.
(* Lexical determinism is unconditional on raw input. It therefore
   cannot distinguish a successfully encoded document from a wrong one. *)
Theorem reparse_does_not_imply_intent {D:Type} (decode:Text->D) desired raw :
 decode raw<>desired ->
 (forall read,SeamReparse.Reparsed read raw) /\ decode raw<>desired.
Proof. intro H. split;[intro;apply SeamReparse.rebuilt|exact H]. Qed.
Print Assumptions reparse_does_not_imply_intent.
