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
Lemma maximum x y a:Nat.max x y<=a <-> x<=a /\ y<=a.
Proof.
 split;[intro H;exact (conj (trans (FenceLookup.max_l _ _) H) (trans (FenceLookup.max_r _ _) H))|].
 intros [L R]. now apply max_up.
Qed.
Lemma in_dirty y box:owns y box=true <->top box<=y /\ y<bottom box.
Proof. unfold owns,Nat.ltb,lt. now rewrite andb_iff,<-!le_bool. Qed.
Theorem one_leaf edge i y box:
 owns y (devicePass edge i box)=true <->
 owns y box=true /\ edge i<=y /\ y<edge (S i).
Proof.
 rewrite !in_dirty. cbn [devicePass crop top bottom]. unfold lt.
 rewrite maximum,minimum. tauto.
Qed.
Lemma forward y p:Nat.leb p y=true <->p<=y.
Proof. symmetry. apply le_bool. Qed.
Lemma backward y p:Nat.leb p y=false <->y<p.
Proof.
 split.
 - intro H. destruct (Adjacent.before_or_at y p) as [A|A];[exact A|]. apply le_bool in A. congruence.
 - intro H. destruct (Nat.leb p y) eqn:E;[|reflexivity].
   apply le_bool in E. exfalso. exact (no_cycle (trans H E)).
Qed.
Lemma passes y box edge i :
 owns y (devicePass edge i box)=
 andb (owns y box) (andb (Nat.leb (edge i) y) (negb (Nat.leb (edge (S i)) y))).
Proof.
 assert (N:forall b,negb b=true <-> b=false) by (intros [];intuition discriminate).
 assert (I:forall a b:bool,(a=true <->b=true)->a=b) by (intros [] [];intuition discriminate).
 apply I. rewrite one_leaf,!andb_iff,N,forward,backward. tauto.
Qed.
Definition ascending (edge:nat->nat):=forall i,edge i<=edge (S i).
Definition exposed (edge:nat->nat) a b y box:=
 andb (owns y box) (andb (Nat.leb (edge a) y) (negb (Nat.leb (edge b) y))).
Lemma later_edge edge:ascending edge ->forall a k,edge a<=edge (a+k).
Proof.
 intros H a k. induction k;[now rewrite <-plus_n_O|].
 rewrite <-plus_n_Sm. exact (trans IHk (H _)).
Qed.
Lemma high y a b: a<=b -> Nat.leb a y=false ->Nat.leb b y=false.
Proof. intros K E. apply backward. apply backward in E. exact (trans E K). Qed.
Theorem partition edge y box : ascending edge -> forall n i,
 length (contributing edge y box (visits i n))=
 if exposed edge i (i+n) y box then 1 else 0.
Proof.
 intros H n. induction n as [|n IH];intro i.
 - rewrite <-plus_n_O. unfold exposed. now destruct (owns y box),(Nat.leb _ _).
 - cbn [visits contributing]. rewrite passes. unfold exposed in *.
   rewrite <-plus_n_Sm. specialize (IH (S i)). cbn [Nat.add] in IH.
   destruct (owns y box) eqn:U;[|exact IH].
   destruct (Nat.leb (edge i) y) eqn:A.
   + destruct (Nat.leb (edge (S i)) y) eqn:B;[exact IH|].
     assert (D:Nat.leb (edge (S (i+n))) y=false) by exact (high _ _ _ (later_edge _ H (S i) n) B).
     cbn [andb negb length]. now rewrite IH,D.
   + rewrite (high _ _ _ (H i) A) in IH. exact IH.
Qed.

Definition phases owner before middle last off dirty cursor lo hi :=
 flat_map (fun _=>window true true lo hi)
          (dispatchFrame owner before middle last off dirty cursor).
Theorem clipped_frame edge owner before middle last off dirty cursor lo hi box y:
 ascending edge ->lo<=hi ->
 length (contributing edge y box (phases owner before middle last off dirty cursor lo hi))=
 if andb (stillCurrent owner before) (exposed edge lo hi y box) then 1 else 0.
Proof.
 intros H L. unfold phases. rewrite frame_dispatch.
 destruct (stillCurrent _ _);[|reflexivity].
 cbn [flat_map window andb]. rewrite append_nil,partition by assumption.
 now rewrite (split_order _ _ (proj1 (le_bool _ _) L)).
Qed.
(* This statement does not depend on monotonicity or exact arithmetic.
   It uses only that the two calls share the same published edge. *)
Theorem no_double_at_seam box edge i y leftEdge rightEdge :
 owns y (crop leftEdge true (edge i) (edge (S i)) box)=true ->
 owns y (crop true rightEdge (edge (S i)) (edge (S (S i))) box)=false.
Proof.
 intro L. destruct (owns y (crop true _ _ _ _)) eqn:R;[|reflexivity].
 apply in_dirty in L,R. cbn [top bottom crop] in L,R.
 destruct L as [_ L]. destruct R as [R _]. unfold lt in L.
 apply minimum in L. apply maximum in R. exfalso.
 exact (no_cycle (trans (proj2 L) (proj2 R))).
Qed.
Lemma single_owner edge y box n a i :
 ascending edge -> a<=i -> i<a+n ->
 owns y (devicePass edge i box)=true ->
 contributing edge y box (visits a n)=[i].
Proof.
 intros H. revert a. induction n as [|n IH];intros a L U K.
 - rewrite <-plus_n_O in U. exfalso. exact (no_cycle (trans U L)).
 - cbn [visits contributing]. destruct (Nat.eqb i a) eqn:E.
   + apply eqb_true in E. subst i. rewrite K.
     pose proof (partition edge y box H n (S a)) as R.
     apply one_leaf in K. unfold exposed in R.
     rewrite (proj2 (backward _ _) (proj2 (proj2 K))) in R.
     destruct (contributing _ _ _ _);[reflexivity|].
     destruct (owns y box);discriminate.
   + assert (B:S a<=i).
     { destruct (Adjacent.before_or_at a i) as [B|B];[exact B|].
       pose proof (both_way L B). subst i. rewrite self_equal in E. discriminate. }
     rewrite <-plus_n_Sm in U. rewrite (IH _ B U K).
     destruct (owns y (devicePass edge a box)) eqn:M;[|reflexivity].
     apply one_leaf in M,K.
     assert (O:edge (S a)<=edge i).
     { pose proof (later_edge edge H (S a) (i-S a)) as V.
       now rewrite (split_order _ _ (proj1 (le_bool _ _) B)) in V. }
     exfalso. exact (no_cycle (trans (proj2 (proj2 M)) (trans O (proj1 (proj2 K))))).
Qed.
Print Assumptions partition.
Print Assumptions clipped_frame.
Print Assumptions no_double_at_seam.
Print Assumptions single_owner.

(* A dirty rectangle is independent of the partition. Reissuing a band
   for the same published frame must hit the identical leaf, even when
   the damage came from different causes or was split differently. *)
Lemma missed edge i n y box:owns y box=false ->
 contributing edge y box (visits i n)=[].
Proof.
 intro H. revert i. induction n;intro i;[reflexivity|].
 cbn [visits contributing]. rewrite passes,H. apply IHn.
Qed.
Theorem stable_damage edge y n start rank :
 ascending edge ->start<=rank -> rank<start+n ->
 edge rank<=y ->y<edge (S rank) ->
 forall dirty,contributing edge y dirty (visits start n)=
   if owns y dirty then [rank] else [].
Proof.
 intros H L R A Z dirty. destruct (owns y dirty) eqn:E;[|now apply missed].
 apply single_owner;try assumption. apply one_leaf. auto.
Qed.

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
Theorem overlapping_damage edge start n rank y :
 ascending edge ->start<=rank ->rank<start+n ->
 edge rank<=y ->y<edge (S rank) ->
 forall boxes old,repaint edge start n y boxes old=
   if dirtyAt y boxes then paint rank y else old.
Proof.
 intros H L R A Z boxes. induction boxes as [|b t IH];intro old;[reflexivity|].
 cbn [repaint dirtyAt]. rewrite IH,(stable_damage edge y n start rank H L R A Z b).
 now destruct (owns y b),(dirtyAt y t).
Qed.
End Painting.
Print Assumptions overlapping_damage.
