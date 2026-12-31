(* These statements quantify over arbitrary old candidates, including
   repeated equal glyphs, and the complete set of current Qt fragments. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering NativeEdit Rank Damage
  CellSpellingProgram CellSpelling OwnerKernel OwnerPath OwnerReplay
  RecoveryPath FrozenPairing.
Set Implicit Arguments.

Lemma boolean_same x y : boolSame x y=true <-> x=y.
Proof. now destruct x,y;intuition discriminate. Qed.

Lemma same_placement a b : placed a b=true <-> a=b.
Proof.
 unfold placed. split.
 - intro H. apply andb_iff in H as [H A]. apply andb_iff in H as [H O].
   apply andb_iff in H as [W L]. apply eqb_true in W,L. apply equal_iff in O,A.
   destruct a,b. cbn in *. congruence.
 - intros ->. rewrite !self_equal,!(proj2 (equal_iff _ _) eq_refl). reflexivity.
Qed.

Theorem object_identity x y : sameObject x y=true <-> x=y.
Proof.
  destruct x as [a|],y as [b|];try solve [cbn;intuition congruence].
  cbn [sameObject occupied andb orb negb]. split.
  - intro Q. apply andb_iff in Q as [Q D]. apply andb_iff in Q as [K T].
    apply andb_iff in T as [T G]. apply same_placement in G.
    apply andb_iff in T as [T C]. apply andb_iff in T as [A B].
    apply (proj1 (boolean_same _ _)) in K,D. apply equal_iff in A,B,C.
    destruct a,b. cbn in *. congruence.
  - intro H. injection H as H. subst b.
    rewrite !(proj2 (boolean_same _ _) eq_refl),!(proj2 (equal_iff _ _) eq_refl),
            (proj2 (same_placement _ _) eq_refl).
    reflexivity.
Qed.

Fixpoint nth {A:Type} (items:list A) pos : option A :=
  match items,pos with
  | [],_=>None | x::_,0=>Some x | _::xs,S p=>nth xs p
  end.

Lemma nth_none (ys:list (option ObjectKey)) p z :
 nth (map (fun _=>None) ys) p<>Some (Some (z:nat)).
Proof. revert p. induction ys;intros [|p];try discriminate;apply IHys. Qed.

Lemma zipped xs ys i p :
 nth (pairSlots xs ys) i=Some (Some p) <->
 exists x,nth xs i=Some x /\ nth ys i=Some (sourceKey x) /\ bounded x=true /\ p=anchor x.
Proof.
 revert xs ys. induction i;intros [|x xs] [|y ys];cbn [pairSlots nth];
   try solve [split;[discriminate|intros [? [A [B _]]];discriminate]].
 - split.
   + destruct (andb _ _) eqn:A;[|discriminate].
     intro P. injection P as P. apply andb_iff in A as [B E]. apply object_identity in E.
     exists x. now subst.
   + intros [z [X [Y [Z P]]]]. injection X as X. injection Y as Y.
     subst z y p. rewrite Z,(proj2 (object_identity _ _) eq_refl). reflexivity.
 - apply IHi.
Qed.

(* The ordinal i is part of the conclusion. In particular matching a
   later equal payload does not prove ownership of the current position.
   A mismatch never shifts the rest of the object stream. *)
Theorem original_ordinal xs ys i p :
 nth (project xs ys) i=Some (Some p) <->
 length xs=length ys /\
 exists x,nth xs i=Some x /\ nth ys i=Some (sourceKey x) /\ bounded x=true /\ p=anchor x.
Proof.
 unfold project. destruct (Nat.eqb (length xs) (length ys)) eqn:L.
 - apply eqb_true in L. split;[intro H;split;[exact L|now apply zipped]|].
   intros [_ H]. now apply zipped.
 - split;[intro H;exfalso;eapply nth_none;exact H|].
   intros [E _]. rewrite E,self_equal in L. discriminate.
Qed.

Theorem no_borrow xs ys i x y :
 nth xs i=Some x -> nth ys i=Some y -> sourceKey x<>y ->
 forall p, nth (project xs ys) i<>Some (Some p).
Proof.
 intros X Y N p H. apply original_ordinal in H as [_ [t [T [U _]]]].
 rewrite X in T. injection T as T. subst t. congruence.
Qed.

(* After all context-dependent spellings have been exhausted, the
   fallback is derived from the selected live units. Their metadata
   contains the original TeX, image, ruby and character properties. *)
Theorem clip_exact a z p runs :
 liveUnits a z p runs=interval (a-p) (z-p) (all runs).
Proof.
 unfold liveUnits. destruct (Nat.eqb a z) eqn:E;[|apply exact_fragments].
 apply eqb_true in E. subst z. unfold interval.
 assert (N:forall n,n-n=0) by (induction n;auto). rewrite N. reflexivity.
Qed.
Definition accepted isolated live rows t :=
 visible t=isolated /\ visible t=live /\ rows=blocks t /\ rows<>[].
Definition check isolated live rows t :=
 andb (andb (equal (visible t) isolated) (equal (visible t) live)) (sameOwner rows (blocks t)).
Lemma check_iff isolated live rows t :
 check isolated live rows t=true <-> accepted isolated live rows t.
Proof.
 unfold accepted,check. split.
 - intro Q. apply andb_iff in Q as [Q S]. apply andb_iff in Q as [A B].
   apply equal_iff in A,B. apply same_owner_iff in S. auto.
 - intros [A [B Q]]. apply andb_iff. split;[|now apply same_owner_iff].
   apply andb_iff. split;now apply equal_iff.
Qed.

Inductive Failed isolated live rows : list Candidate->Prop :=
| NoCandidates : Failed isolated live rows []
| Rejected x xs : ~accepted isolated live rows x -> Failed isolated live rows xs ->
                  Failed isolated live rows (x::xs).

Theorem choose_exact isolated live rows candidates fallback :
 let result:=chooseGap isolated live rows candidates fallback in
 (exists pre t post, candidates=pre++t::post /\ Failed isolated live rows pre /\
                     accepted isolated live rows t /\ result=wire t) \/
 (Failed isolated live rows candidates /\ result=fallback).
Proof.
 induction candidates as [|x xs IH];[right;split;[constructor|reflexivity]|].
 cbn [chooseGap]. fold (check isolated live rows x).
 destruct (check _ _ _ _) eqn:C.
 - left. exists [],x,xs. split;[reflexivity|]. split;[constructor|].
   split;[now apply check_iff|reflexivity].
 - assert (N:~accepted isolated live rows x) by (intro A;apply check_iff in A;congruence).
   destruct IH as [[p [t [q [E [F T]]]]]|[F T]].
   + left. exists (x::p),t,q. split;[cbn;now rewrite E|]. split;[now constructor|exact T].
   + right. split;[now constructor|exact T].
Qed.

Theorem rejected_gap_live isolated live rows proposals
    (encode:list Atom->Text) a z p runs :
 Failed isolated live rows proposals ->
 chooseGap isolated live rows proposals (encode (liveUnits a z p runs))=
 encode (interval (a-p) (z-p) (all runs)).
Proof.
 intro H. rewrite clip_exact. induction H;[reflexivity|].
 cbn [chooseGap]. fold (check isolated live rows x).
 destruct (check _ _ _ _) eqn:C;[|exact IHFailed].
 exfalso. apply H. now apply check_iff.
Qed.

(* The index selects the corresponding full owner even if earlier
   owners were rewritten to a different length. *)
Theorem repaired_values xs :
 snd (repair xs)=map (fun t=>OwnerPath.reconcile (replayed t) (proposal t) (emitted t)) xs.
Proof.
 induction xs as [|t xs IH];[reflexivity|]. cbn [repair map].
 destruct (repair xs) as [d values]. cbn in IH. now rewrite IH.
Qed.
Theorem rejection_is_sticky pre x post :
 replayed x=false -> fst (repair (pre++x::post))=true.
Proof.
 intro E. induction pre as [|t pre IH];cbn [repair app].
 - rewrite E. now destruct (repair post).
 - destruct (repair (pre++x::post)) as [d v]. cbn in IH. subst d. now destruct (replayed t).
Qed.
Lemma element_after {A:Type} (f:A->Text) pre x post :
 nth (map f (pre++x::post)) (length pre)=Some (f x).
Proof. induction pre;[reflexivity|exact IHpre]. Qed.
Theorem per_owner pre x post :
 nth (snd (repair (pre++x::post))) (length pre)=
   Some (if replayed x then proposal x else emitted x).
Proof. rewrite repaired_values,element_after. unfold OwnerPath.reconcile. now destruct (replayed x). Qed.

Theorem never_reuse_rejected pre post old current a b live :
 inlineKey a<>inlineKey b \/ role a<>role b ->
 let ok:=sameOwner (old++a::current) (old++b::current) in
 forall rejected,
 let output:=repair (pre++slot rejected live ok::post) in
 fst output=true /\ nth (snd output) (length pre)=Some live.
Proof.
 intros D ok rejected. unfold ok. rewrite (changed_payload old current a b D).
 split;[apply rejection_is_sticky;reflexivity|now rewrite per_owner].
Qed.
Print Assumptions original_ordinal.
Print Assumptions no_borrow.
Print Assumptions choose_exact.
Print Assumptions rejected_gap_live.
Print Assumptions never_reuse_rejected.
