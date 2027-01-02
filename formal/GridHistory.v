(* Replay of a geometry record is a property operation, not a text
   substitution. Optional properties distinguish missing values and 0.
   The document-local object number always belongs to the live host. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations NativeEdit Rank Balance Rendering Restriction
 Damage TableState TableHistoryProgram.

Definition fits k d t :=
 rootRank k<blockCount d /\ atRank d=Some t /\
 frameStart (shape t)=firstPosition d /\ rowCount (shape t)=expectedRows k /\
 columnCount (shape t)=expectedCols k /\
 match targetRow k with None=>True | Some r=>r<expectedRows k end.
Lemma outside_bound a b : Nat.leb a b=false <-> b<a.
Proof.
 revert a. induction b as [|b IH];intros [|a];cbn.
 - split;[discriminate|intro H;inversion H].
 - split;[intro;apply le_n_S,le_0_n|reflexivity].
 - split;[discriminate|intro H;inversion H].
 - split;[intro H;apply le_n_S,IH,H|intro H;apply IH,le_S_n,H].
Qed.

Definition overwrite old current :=
 slot (column current) (spanRows current) (vertical (attributes old) (attributes current)).

Definition rowUpdate saved live r width :=
 restoreRow (captureRow saved r 0 width) r live.

Definition sameSlots k saved current :=
 forall r, targetRow k=Some r ->
 forall j,j<expectedCols k ->
 takeSlot (cells saved r j) j=takeSlot (cells current r j) j.
Definition refreshed (d:Located) t := located (blockCount d) (firstPosition d) (Some t).
