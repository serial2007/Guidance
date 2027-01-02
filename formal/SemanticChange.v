(* Permission to retain an old spelling is semantic. Equal UTF-16, or
   even an empty sequence of UTF-16, does not discharge it. A format run
   is observed by all its authored fields, not by a hash or widget id. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Selection Restriction Damage Bridge Reload IndexedRows ScopeBoundaries
 OwnerKernel OwnerPath OwnerReplay SemanticProgram.
Require SemanticKernel PageSplice SparseReplay ReceiptSelection.

Lemma split_equal (a b x y:Text):length a=length b -> a++x=b++y -> a=b /\ x=y.
Proof.
 intros L H. pose proof (f_equal (firstn (length a)) H) as Q.
 pose proof (f_equal (skipn (length a)) H) as W.
 rewrite keep_prefix,L,keep_prefix in Q. rewrite drop_prefix,L,drop_prefix in W. auto.
Qed.
Lemma bits a b:bit a=bit b -> a=b.
Proof. destruct a,b;intuition discriminate. Qed.
Lemma list_exact a b:sameList a b=true <-> a=b.
Proof.
 destruct a as [[s l]|],b as [[t r]|];try solve [intuition discriminate|now split].
 cbn [sameList SemanticKernel.list]. split.
 - intros E. apply andb_iff in E as [F G]. apply eqb_true in F. apply equal_iff in G. now subst.
 - intro H. injection H as -> ->. rewrite self_equal. apply equal_iff. reflexivity.
Qed.
Lemma item_key a b:listKey a=listKey b -> a=b.
Proof.
 destruct a as [[s l]|],b as [[t r]|];try discriminate;[intro H;injection H as -> ->|];auto.
Qed.
Lemma table_and_list a b m n:
 cellKey a++listKey m=cellKey b++listKey n -> a=b /\ m=n.
Proof.
 destruct a as [[[[r c] h] w]|],b as [[[[i j] x] y]|];try discriminate.
 - cbn [cellKey app]. intro H. injection H as -> -> -> -> T. now split;[|apply item_key].
 - intro H. injection H as H. split;[reflexivity|now apply item_key].
Qed.
Lemma labels_injective a:forall b x y,labels a x=labels b y->a=b /\ x=y.
Proof.
 induction a as [|u a IH];intros [|v b] x y H;try discriminate.
 - injection H as ->. now split.
 - injection H as K E. destruct (split_equal _ _ _ _ K E) as [-> R].
   destruct (IH _ _ _ R) as [-> ->]. now split.
Qed.
Lemma decoration_exact a b x y:
 decorate a x=decorate b y->a=b /\ x=y.
Proof.
 destruct a as [l p r css],b as [m q t attr].
 unfold decorate. cbn [identifiers codeStyle explicitBlock literalCell].
 intro H. destruct (labels_injective _ _ _ _ H) as [-> R].
 injection R as K E. destruct (split_equal _ _ _ _ K E) as [-> V].
 destruct p,q,r,t;try discriminate;injection V as ->;now split.
Qed.
Theorem all_properties a b:equal (tag a) (tag b)=true <-> a=b.
Proof.
 rewrite equal_iff. split;[|now intros ->].
 destruct a as [u v w pc pl h m k q i l f g s t],b as [a b c pc' pl' h' m' d q' i' l' f' g' s' t'].
 unfold tag. cbn [literal code rule priorCode priorList heading task hard quote indentation language paragraph cell listing decoration].
 intro H0. destruct (decoration_exact _ _ _ _ H0) as [-> E]. injection E as A B C P Q D F G H I K L.
 apply bits in A,B,C,P,Q,G.
 apply split_equal in L as [L R];[|exact K].
 injection R as X Y. apply split_equal in Y as [Y Z];[|exact X].
 apply table_and_list in Z as [Z S]. now subst.
Qed.

Theorem every_unit fuel :forall a b,compareRuns fuel a b=true ->
 forall p,styleAt p a=styleAt p b.
Proof.
 induction fuel as [|n IH];intros [|a l] [|b r] H p;try reflexivity;try discriminate.
 cbn [compareRuns] in H. destruct (equal _ _) eqn:E;[|discriminate]. apply equal_iff in E.
 specialize (IH _ _ H p). cbn [styleAt]. rewrite E.
 destruct (Nat.ltb p (endAt a)) eqn:A,(Nat.ltb p (endAt b)) eqn:B;[reflexivity| | |].
 - apply less_true,le_bool in B. apply le_bool in A.
   assert (K:endAt b<endAt a) by exact (trans (le_n_S _ _ B) A).
   rewrite (proj1 (le_bool _ _) (trans (le_S _ _ (le_n _)) K)) in IH.
   assert (N:Nat.leb (endAt a) (endAt b)=false).
   { destruct (Nat.leb _ _) eqn:G;[|reflexivity]. apply le_bool in G. exfalso. exact (no_cycle (trans K G)). }
   rewrite N in IH. cbn [styleAt] in IH. unfold Nat.ltb in IH. now rewrite (proj1 (le_bool _ _) A),E in IH.
 - apply less_true,le_bool in A. apply le_bool in B.
   assert (K:endAt a<endAt b) by exact (trans (le_n_S _ _ A) B).
   rewrite (proj1 (le_bool _ _) (trans (le_S _ _ (le_n _)) K)) in IH.
   assert (N:Nat.leb (endAt b) (endAt a)=false).
   { destruct (Nat.leb _ _) eqn:G;[|reflexivity]. apply le_bool in G. exfalso. exact (no_cycle (trans K G)). }
   rewrite N in IH. cbn [styleAt] in IH. unfold Nat.ltb in IH. now rewrite (proj1 (le_bool _ _) B) in IH.
 - destruct (Nat.leb _ _) eqn:X in IH;destruct (Nat.leb _ _) eqn:Y in IH;
     cbn [styleAt] in IH;rewrite ?A,?B in IH;exact IH.
Qed.

(* Coverage of an actual block is independent of comparing its style.
   If two iterators stop early at the same point, comparing the returned
   values alone would leave two missing attributes indistinguishable. *)
Fixpoint covers size cursor rs :=
 match rs with
 | []=>cursor=size
 | r::tail=>beginsAt r=cursor /\ cursor<endAt r /\ endAt r<=size /\
            covers size (endAt r) tail
 end.
Lemma fits_iff size cursor r :
 fits size cursor r=true <->
 beginsAt r=cursor /\ cursor<endAt r /\ endAt r<=size.
Proof.
 unfold fits,SemanticKernel.fragment. split.
 - intro H. apply andb_iff in H as [H L].
   apply andb_iff in H as [H P]. apply andb_iff in H as [E A].
   apply eqb_true in E. subst cursor.
   assert (F:beginsAt r<endAt r).
   { destruct (Nat.leb (endAt r) (beginsAt r)) eqn:C.
     - apply le_bool in C. rewrite (PageSplice.zero_sub C) in P. discriminate.
     - now apply PageSplice.opposite. }
   assert (D:beginsAt r<=endAt r) by now apply PageSplice.weak.
   apply (add_within _ _ _ A) in L. rewrite (SparseReplay.count_gap D) in L.
   split;[reflexivity|]. split;[exact F|now apply le_bool].
 - intros [-> [P L]]. pose proof (PageSplice.weak P) as D.
   apply andb_iff. split.
   + apply andb_iff. split.
     * apply andb_iff. split;[apply self_equal|apply le_bool;exact (trans D L)].
     * pose proof (SparseReplay.count_gap D) as E.
       destruct (endAt r-cursor) as [|n];[|reflexivity].
       rewrite <-plus_n_O in E. rewrite <-E in P. exact (False_rect _ (Bridge.no_cycle P)).
   + apply suffix_fits. rewrite (SparseReplay.count_gap D). now apply le_bool.
Qed.
Theorem covered_iff n : forall size i j xs ys,
 compareCovered n size i j xs ys=true <->
 covers size i xs /\ covers size j ys /\ compareRuns n xs ys=true.
Proof.
 induction n as [|n IH];intros size i j [|a xs] [|b ys];
    try solve [cbn [compareCovered compareRuns];intuition discriminate].
 all:try solve [cbn [compareCovered compareRuns covers];rewrite andb_iff;split;
   [intros [A B];apply eqb_true in A,B;auto|intros [-> [-> _]];now rewrite self_equal]].
 cbn [compareCovered covers compareRuns].
 destruct (andb (andb _ _) _) eqn:G.
 - apply andb_iff in G as [G E]. apply andb_iff in G as [A B].
   apply fits_iff in A,B. rewrite E,IH.
   destruct (Nat.leb (endAt a) (endAt b)),(Nat.leb (endAt b) (endAt a));cbn [covers];tauto.
 - split;[discriminate|].
   intros [[A [B [C _]]] [[D [F [K _]]] T]].
   rewrite (proj2 (fits_iff _ _ _) (conj A (conj B C))),
           (proj2 (fits_iff _ _ _) (conj D (conj F K))) in G.
   destruct (equal _ _);discriminate.
Qed.

Theorem witnessed size rs : forall cursor,
 covers size cursor rs -> forall i,cursor<=i ->i<size ->
 exists r,ReceiptSelection.member r rs /\ beginsAt r<=i /\ i<endAt r /\ styleAt i rs=Some (face r).
Proof.
 induction rs as [|r t IH];intros cursor C i L H.
 - cbn [covers] in C. subst cursor. exfalso. exact (PageSplice.separate H L).
 - destruct C as [A [B [D T]]]. cbn [styleAt]. destruct (Nat.ltb i (endAt r)) eqn:X.
   + exists r. split;[now left|]. apply le_bool in X. now rewrite A.
   + apply less_true,le_bool in X. destruct (IH _ T _ X H) as [s [M K]].
     exists s. split;[now right|exact K].
Qed.
Theorem complete_evidence a b r s l t :
 equivalent a b r s l t=true ->
 covers (length a) 0 l /\ covers (length a) 0 t /\
 forall i,i<length a ->exists f,styleAt i l=Some f /\ styleAt i t=Some f.
Proof.
 unfold equivalent,agrees. intro H. apply andb_iff in H as [_ W].
 apply covered_iff in W as [C [D E]]. split;[exact C|]. split;[exact D|].
 intros i L. destruct (witnessed _ _ _ C _ (le_0_n _) L) as [k [_ [_ [_ P]]]].
 exists (face k). rewrite <-(every_unit _ _ _ E i). now split.
Qed.
Print Assumptions complete_evidence.
Theorem no_text_shortcut a b r s l t :
 equivalent a b r s l t=true ->
 a=b /\ r=s /\ sameList (listing r) (listing s)=true /\ forall p,styleAt p l=styleAt p t.
Proof.
 unfold equivalent,agrees. intro H. apply andb_iff in H as [X W]. apply andb_iff in X as [U V].
 apply equal_iff in U. apply all_properties in V. subst.
 apply covered_iff in W as [_ [_ M]].
 repeat split;try apply list_exact;try reflexivity. exact (every_unit _ _ _ M).
Qed.
Print Assumptions all_properties.
Print Assumptions every_unit.
Print Assumptions no_text_shortcut.
