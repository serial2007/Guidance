(* A paragraph is delivered with its actual text and half-open style
   fragments. No source or final logical unit tape arrives from the caller.
   Splits inside a run may differ across the two observations. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender StringEditor Rendering Operations NativeEdit Damage IntentTape.
Require SemanticChange.
Require SemanticProgram SemanticProjection StructuralRoute OwnerPath OwnerReplay.
Module M:=SemanticProgram.
Module P:=SemanticProjection.
Definition stream xs:=flat_map (fun r=>line (P.signature r)) xs.

Lemma delimit r s left right:
 forall (x y:Text) i j xs ys,
 glyphs r x (P.lookupRange i (length x) xs)++stream left=
 glyphs s y (P.lookupRange j (length y) ys)++stream right ->
 x=y /\ P.lookupRange i (length x) xs=P.lookupRange j (length y) ys /\
 stream left=stream right.
Proof.
 induction x as [|c x IH];intros [|v y] i j xs ys A.
 - exact (conj eq_refl (conj eq_refl A)).
 - destruct left;discriminate.
 - destruct right;discriminate.
 - cbn [P.lookupRange length glyphs app] in A. injection A as _ C F Q.
   destruct (IH _ _ _ _ _ Q) as [T [E R]]. cbn [length P.lookupRange].
   split;[now rewrite T,C|]. split;[now rewrite E,F|exact R].
Qed.
Theorem unpack xs:forall ys,stream xs=stream ys->
 map P.signature xs=map P.signature ys.
Proof.
 induction xs as [|h t IH];intros [|g l] A;try discriminate;[reflexivity|].
 change (Start (M.shape h)::(glyphs (stable (M.shape h)) (M.data h) (P.inline h)++stream t)=
         Start (M.shape g)::(glyphs (stable (M.shape g)) (M.data g) (P.inline g)++stream l)) in A.
 injection A as S H. unfold P.inline in H.
 destruct (delimit _ _ _ _ _ _ _ _ _ _ H) as [T [F R]].
 cbn [map]. rewrite (IH _ R). f_equal. unfold P.signature. fold (P.inline h) (P.inline g) in F.
 now rewrite S,T,F.
Qed.

Definition projection mode d := (P.nativeText d,image mode d).
(* The fragment partition is derived before either side is compared. *)
Fixpoint walk size at_ spans:=
 match spans with
 | []=>Nat.eqb at_ size
 | h::t=>andb (M.fits size at_ h) (walk size (M.endAt h) t) end.
Lemma walked n rs:forall i,walk n i rs=true <->SemanticChange.covers n i rs.
Proof.
 induction rs as [|h t IH];intros i;cbn [walk SemanticChange.covers].
 - split;[apply eqb_true|intros ->;apply self_equal].
 - rewrite andb_iff,SemanticChange.fits_iff,IH. tauto.
Qed.
Fixpoint rows xs:=match xs with
 | []=>true
 | h::t=>andb (walk (length (M.data h)) 0 (M.runs h)) (rows t) end.
Lemma exact_rows xs:rows xs=true <-> P.completeRows xs.
Proof.
 induction xs as [|h t IHxs];[cbn; intuition|].
 change (andb (walk (length (M.data h)) 0 (M.runs h)) (rows t)=true <-> P.completeRow h /\ P.completeRows t). rewrite andb_iff,walked,IHxs;reflexivity.
Qed.
Definition valid d:=match P.contents d with []=>false | xs=>rows xs end.
Lemma scope d:valid d=true <-> P.contents d<>[] /\ P.completeRows (P.contents d).
Proof.
 unfold valid. destruct (P.contents d) as [|h t].
 - split;[discriminate|tauto].
 - rewrite exact_rows. intuition discriminate.
Qed.
Definition checked mode d :=
 if valid d then Some (projection mode d) else None.
Theorem reflects mode a b:
 P.nativeGate mode a b=true <->
 exists key, checked mode a=Some key /\ checked mode b=Some key.
Proof.
 unfold checked. split.
 - intro H. pose proof (proj1 (P.gate_evidence 0 _ _ _ H)) as E.
   apply P.native_gate_iff in H as [T [N [Q [X [Y G]]]]].
   assert (Z:P.contents b<>[]).
   { intro J. rewrite J in Q. destruct (P.contents a);[contradiction|discriminate]. }
   rewrite (proj2 (scope a) (conj N X)),(proj2 (scope b) (conj Z Y)).
   unfold projection. rewrite T,(IntentTape.shared _ _ _ _ E). now eexists.
 - intros [key [A B]]. destruct (valid a) eqn:L;[|discriminate].
   destruct (valid b) eqn:R;[|discriminate].
   rewrite <-B in A. unfold projection,image in A. injection A as T K G.
   apply scope in L as [N X]. apply scope in R as [_ Y].
   apply P.native_gate_iff. exact (conj T (conj N (conj (unpack _ _ K) (conj X (conj Y G))))).
Qed.
