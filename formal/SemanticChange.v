(* Permission to retain an old spelling is semantic. Equal UTF-16, or
   even an empty sequence of UTF-16, does not discharge it. A format run
   is observed by all its authored fields, not by a hash or widget id. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Selection Restriction Damage Bridge Reload IndexedRows ScopeBoundaries
 OwnerKernel OwnerPath OwnerReplay SemanticProgram.
Require SemanticKernel.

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
Theorem all_properties a b:equal (tag a) (tag b)=true <-> a=b.
Proof.
 rewrite equal_iff. split;[|now intros ->].
 destruct a as [u v w h m k q i l f g s],b as [a b c h' m' d q' i' l' f' g' s'].
 unfold tag. cbn [literal code rule heading task hard quote indentation language paragraph cell listing].
 intro E. injection E as A B C D F G H I K L.
 apply bits in A,B,C,G.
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
Theorem no_text_shortcut a b r s l t :
 equivalent a b r s l t=true ->
 a=b /\ r=s /\ sameList (listing r) (listing s)=true /\ forall p,styleAt p l=styleAt p t.
Proof.
 unfold equivalent,agrees. intro H. apply andb_iff in H as [X W]. apply andb_iff in X as [U V].
 apply equal_iff in U. apply all_properties in V. subst.
 repeat split;try apply list_exact;try reflexivity. exact (every_unit _ _ _ W).
Qed.
Print Assumptions all_properties.
Print Assumptions every_unit.
Print Assumptions no_text_shortcut.
