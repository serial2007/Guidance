(* Coordinate ranks are relative to a common origin. Heights need not be
   positive after rounding. A collapsed interval owns no device pixels. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Bridge Selection Restriction Damage Reload ScopeBoundaries PaintPassProgram
 FrameProgram FrameLifetime MarkerPaint.
Require RuleHistory FenceLookup.

Lemma minimum x y a : a<=Nat.min x y <-> a<=x /\ a<=y.
Proof.
 destruct (le_choice x y) as [H|H].
 - rewrite (RuleHistory.min_exact _ _ H). split;[intro L;exact (conj L (trans L H))|tauto].
 - assert (E:Nat.min x y=y).
   { clear -H. revert x H. induction y;intros [|x] B;try reflexivity;[inversion B|].
     cbn. f_equal. now apply IHy,le_S_n. }
   rewrite E. split;[intro L;exact (conj (trans L H) L)|tauto].
Qed.

Definition ascending (edge:nat->nat):=forall i,edge i<=edge (S i).
Definition exposed (edge:nat->nat) a b y box:=
 andb (owns y box) (andb (Nat.leb (edge a) y) (negb (Nat.leb (edge b) y))).

Definition phases owner before middle last off dirty cursor lo hi :=
 flat_map (fun _=>window true true lo hi)
          (dispatchFrame owner before middle last off dirty cursor).

(* This statement does not depend on monotonicity or exact arithmetic.
   It uses only that the two calls share the same published edge. *)

(* A dirty rectangle is independent of the partition. Reissuing a band
   for the same published frame must hit the identical leaf, even when
   the damage came from different causes or was split differently. *)

Section Painting.
Context {Pixel:Type}.
Variable paint:nat->nat->Pixel.
(* Per-pixel Qt contract: an affected pixel is restored from the current
   background plus the ordered native passes; replacement is independent
   of the previous backing store. The old value survives outside damage. *)
Fixpoint redrawn y commands (old:Pixel) :=
 match commands with []=>old | i::t=>redrawn y t (paint i y) end.
Fixpoint repaint edge start n y damage (old:Pixel) :=
 match damage with
 | []=>old
 | box::t=>repaint edge start n y t
    (redrawn y (contributing edge y box (visits start n)) old) end.
Fixpoint dirtyAt y (damage:list Band) :=
 match damage with []=>false | b::t=>orb (owns y b) (dirtyAt y t) end.

End Painting.
