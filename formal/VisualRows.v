(* Geometry of the native editing mirror is an arbitrary observation.
   In a projected view it cannot suppress any row of the painted leaf.
   The proof is on the shared row extent before viewport clipping. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering NativeEdit Rank Balance Damage
 Kernel PaintPassProgram.

Theorem one_projection leaf mirror stale empty width measured pitch :
 rowGeometry true leaf mirror empty width measured pitch=
 rowGeometry true leaf stale empty width measured pitch.
Proof. reflexivity. Qed.
Theorem native_only native leaf stale empty width measured pitch :
 rowGeometry false leaf native empty width measured pitch=
 rowGeometry false stale native empty width measured pitch.
Proof. reflexivity. Qed.
Theorem existing_band window leaf native empty width measured pitch :
 0<measured ->0<extent (rowGeometry window leaf native empty width measured pitch).
Proof.
 intro M. unfold rowGeometry. cbn zeta.
 destruct (usePitch _ _) eqn:P;[|exact M].
 unfold usePitch in P. apply andb_iff in P as [K S].
 apply le_bool in K,S. destruct pitch as [|n];[inversion K|].
 cbn [extent Nat.mul]. exact (trans S (plus_left _ _)).
Qed.
Theorem empty_paragraph window leaf native width height step :
 shaped (visual window leaf native)=0 ->0<height ->
 let row:=rowGeometry window leaf native true width height step in
 backgroundWidth row=width /\
 extent row=(if positive step then step else height) /\
 firstHeight row=extent row.
Proof.
 intros H P. unfold rowGeometry. rewrite H. unfold positive.
 assert (HT:Nat.ltb 0 height=true) by now apply le_bool. rewrite HT. cbn [displayedLines usePitch Nat.eqb].
 destruct step;[repeat split|]. cbn [extent firstHeight backgroundWidth].
 assert (M:forall n,n*1=n).
 { induction n;[reflexivity|]. cbn [Nat.mul]. now rewrite IHn. }
 now rewrite M.
Qed.
Theorem no_missing_ink window leaf native empty width height step :
 0<width ->0<backgroundWidth (rowGeometry window leaf native empty width height step).
Proof.
 intro W. unfold rowGeometry. cbn [backgroundWidth].
 destruct (andb _ _) eqn:C;[|exact W].
 apply andb_iff in C as [_ C]. unfold useGlyphBox in C.
 apply andb_iff in C as [K _]. apply le_bool. exact K.
Qed.
Print Assumptions one_projection.
Print Assumptions existing_band.
Print Assumptions empty_paragraph.
Print Assumptions no_missing_ink.

(* The same frame supplies the row extent, the leading line and the
   background. Missing glyphs or a stale mirror cannot consume a rank.
   No claim is made about hidden rows or a missing source owner. *)
Theorem first_visible window leaf native empty width height step :
 0<height ->0<step ->
 0<firstHeight (rowGeometry window leaf native empty width height step).
Proof.
 intros H S. unfold rowGeometry. cbn zeta.
 assert (P:positive step=true) by (apply le_bool;assumption).
 assert (M:positive height=true) by (apply le_bool;assumption).
 rewrite P,M. destruct (shaped (visual window leaf native)) as [|n].
 - destruct empty;exact S || exact H.
 - exact S.
Qed.
Theorem visible_owner window leaf native empty width height step start rank previous paper valid join :
 0<height ->0<width ->0<step ->
 let row:=rowGeometry window leaf native empty width height step in
 gutter false true true true false false (start+rank) start row=Some (S rank) /\
 0<extent row /\ 0<backgroundWidth row /\
 firstn 1 (bands true true (positive step) previous paper valid (extent row) join)=[extent row].
Proof.
 intros H W S row.
 assert (L:positive (firstHeight row)=true) by (apply le_bool;now apply first_visible).
 assert (P:positive step=true) by (apply le_bool;assumption).
 assert (R:start+rank-start=rank) by (induction start;[destruct rank;reflexivity|exact IHstart]).
 split;[unfold gutter;now rewrite L,R|].
 split;[now apply existing_band|]. split;[now apply no_missing_ink|].
 rewrite P. reflexivity.
Qed.
Print Assumptions visible_owner.
