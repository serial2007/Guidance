(* The iterators can advance independently. Completeness requires
   proving that neither side can run out of fragments or fuel first if
   both are contiguous and their per-position observations agree. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Operations Rendering StringEditor NativeEdit
 Rank Balance Selection Restriction Damage Bridge OwnerPath OwnerReplay
 SemanticProgram SemanticChange.
Require PageSplice.

Definition active size k xs :=
 match xs with
 | []=>k=size
 | x::t=>k<endAt x /\ endAt x<=size /\ covers size (endAt x) t end.
Lemma start size k xs:covers size k xs->active size k xs.
Proof. destruct xs;[now intros|intros [_ H];exact H]. Qed.
Lemma later k x t i :
 endAt x<=i ->k<=endAt x ->styleAt i (x::t)=styleAt i t.
Proof.
 intros L _. cbn [styleAt]. now rewrite (less_false _ _ (proj1 (le_bool _ _) L)).
Qed.

Lemma enough fuel : forall size k xs ys,
 length xs+length ys<=fuel ->active size k xs ->active size k ys ->
 (forall i,k<=i->i<size->styleAt i xs=styleAt i ys) ->
 compareRuns fuel xs ys=true.
Proof.
 induction fuel as [|n IH];intros size k [|x xs] [|y ys] F A B E;
  try reflexivity;
  try solve [cbn [active] in A,B;subst k;destruct A as [X [Y _]];exfalso;exact (PageSplice.separate X Y)
             |cbn [active] in A,B;subst k;destruct B as [X [Y _]];exfalso;exact (PageSplice.separate X Y)].
 - inversion F.
 - destruct A as [L [U X]]. destruct B as [R [V Y]].
   pose proof (E k (le_n _) (trans L U)) as T.
   cbn [styleAt] in T. unfold Nat.ltb in T.
   rewrite (proj1 (le_bool _ _) L),(proj1 (le_bool _ _) R) in T.
   injection T as D. cbn [compareRuns]. rewrite (proj2 (equal_iff _ _) D).
   cbn [length Nat.add] in F. apply le_S_n in F.
   destruct (Nat.leb (endAt x) (endAt y)) eqn:P,(Nat.leb (endAt y) (endAt x)) eqn:Q.
   + apply le_bool in P,Q. pose proof (both_way P Q) as A.
     apply (IH size (endAt x));[rewrite <-plus_n_Sm in F;exact (trans (le_S _ _ (le_n _)) F)|
               now apply start|rewrite A;now apply start|].
     intros i I J. specialize (E i (trans (PageSplice.weak L) I) J).
     rewrite (later _ _ _ _ I (PageSplice.weak L)),
       (later _ _ _ _ (trans Q I) (PageSplice.weak R)) in E. exact E.
   + apply (IH size (endAt x));[exact F|now apply start| |].
     * split;[now apply PageSplice.opposite|auto].
     * intros i I J. specialize (E i (trans (PageSplice.weak L) I) J).
       now rewrite (later _ _ _ _ I (PageSplice.weak L)) in E.
   + apply (IH size (endAt y));[now rewrite <-plus_n_Sm in F| |now apply start|].
     * split;[now apply PageSplice.opposite|auto].
     * intros i I J. specialize (E i (trans (PageSplice.weak R) I) J).
       now rewrite (later _ _ _ _ I (PageSplice.weak R)) in E.
   + exfalso. apply PageSplice.opposite in P,Q. exact (PageSplice.separate P (PageSplice.weak Q)).
Qed.

Theorem native_iff a b :
 nativeMatch a b=true <->
 data a=data b /\ shape a=shape b /\
 covers (length (data a)) 0 (runs a) /\ covers (length (data b)) 0 (runs b) /\
 forall i,i<length (data a) ->styleAt i (runs a)=styleAt i (runs b).
Proof.
 unfold nativeMatch,equivalent,OwnerKernel.agrees.
 rewrite !andb_iff,!equal_iff,covered_iff. split.
 - intros [[D S] [A [B M]]]. apply equal_iff,all_properties in S.
   split;[exact D|]. split;[exact S|]. split;[exact A|]. split;[now rewrite <-D|].
   intros i _. exact (every_unit _ _ _ M i).
 - intros [D [S [A [B M]]]]. rewrite <-D in B.
   split;[split;congruence|]. split;[exact A|]. split;[exact B|].
   apply (enough _ _ 0 _ _ (le_n _) (start _ _ _ A) (start _ _ _ B)). intros. auto.
Qed.
Print Assumptions native_iff.
