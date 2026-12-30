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
Theorem resolve_exact k d present negative t :
 resolveTarget k d present negative=Some t <->
 present=true /\ negative=false /\ fits k d t.
Proof.
 unfold resolveTarget,rejectTarget,matchTable,fits,rowInRange.
 split.
 - destruct present,negative;try discriminate.
   destruct (Nat.leb (blockCount d) _) eqn:B;[discriminate|].
   destruct (atRank d) as [u|];[|discriminate].
   cbn [orb negb]. destruct (andb _ _) eqn:G;[|discriminate].
   intro E. injection E as E. subst u.
   apply andb_iff in G as [G R]. apply andb_iff in G as [G C].
   apply andb_iff in G as [G N]. apply andb_iff in G as [_ F].
   apply eqb_true in F,N,C. apply outside_bound in B.
   repeat split;try assumption. destruct (targetRow k);[apply le_bool,R|exact I].
 - intros [-> [-> [B [At [F [N [C R]]]]]]]. apply outside_bound in B.
   rewrite B,At,F,N,C,!self_equal. destruct (targetRow k);[|reflexivity].
   apply le_bool in R. unfold Nat.ltb. now rewrite R.
Qed.
Theorem shape_rejected k data x y d selected same a p :
 (forall t,~fits k d t) ->
 shapeStep (geometry k data x y) d selected same a p=None.
Proof.
 intro H. unfold shapeStep. cbn [address]. destruct (resolveTarget _ _ _ _) eqn:E;[|reflexivity].
 apply resolve_exact in E as [_ [_ F]]. now destruct (H _ F).
Qed.
Theorem record_filter bound removed added resizing restoring automatic recorded :
 gridChange bound removed added resizing restoring automatic=true ->
 recordOnce automatic recorded=true ->
 bound=true /\ removed=added /\ automatic=false /\ recorded=false /\
 (resizing=true \/ restoring=true).
Proof.
 unfold gridChange,recordOnce. intros A B. apply andb_iff in A as [A R].
 apply andb_iff in A as [G E]. apply eqb_true in E.
 destruct automatic,recorded,resizing,restoring;cbn in *;intuition discriminate.
Qed.

Lemma padding_only old current :
 vertical old current=property (topPad old) (bottomPad old)
        (otherProperties current) (hostIndex current) (body current).
Proof.
 unfold vertical. destruct (Nat.eqb _ _) eqn:E;[|reflexivity].
 apply eqb_true in E. now rewrite E.
Qed.
Definition overwrite old current :=
 slot (column current) (spanRows current) (vertical (attributes old) (attributes current)).
Lemma same_index data r j value :
 updateCell data r j value r j=slot (column (data r j)) (spanRows (data r j)) value.
Proof. unfold updateCell. now rewrite !self_equal. Qed.
Lemma other_index data r j value i k :
 i<>r \/ k<>j -> updateCell data r j value i k=data i k.
Proof.
 intro H. unfold updateCell. destruct (Nat.eqb r i) eqn:E,(Nat.eqb j k) eqn:F;try reflexivity.
 apply eqb_true in E,F. intuition congruence.
Qed.
Lemma unchanged_outside f r n : forall j current i k,
 i<>r \/ k<j \/ j+n<=k ->
 restoreRow (captureRow f r j n) r current i k=current i k.
Proof.
 induction n as [|n IH];intros j current i k H;[reflexivity|].
 assert (N:i<>r \/ k<S j \/ S j+n<=k).
 { rewrite <-plus_n_Sm in H. destruct H as [A|[A|A]];auto using le_S. }
 cbn [captureRow]. destruct (takeSlot _ _);[|now apply IH].
 cbn [restoreRow]. rewrite IH by exact N. apply other_index.
 destruct H as [A|[A|A]];[now left|right|right];intro E;subst k.
 - apply outside_bound in A. now rewrite leb_refl in A.
 - rewrite <-plus_n_Sm in A. assert (X:j<j) by exact (trans (le_n_S _ _ (plus_left _ _)) A).
   apply outside_bound in X. now rewrite leb_refl in X.
Qed.

Theorem padding_at f r n : forall j current k,
 j<=k -> k<j+n ->
 restoreRow (captureRow f r j n) r current r k=
 if takeSlot (f r k) k then overwrite (f r k) (current r k) else current r k.
Proof.
 induction n as [|n IH];intros j current k J K.
 - rewrite <-plus_n_O in K. apply outside_bound in K. apply le_bool in J. congruence.
 - rewrite <-plus_n_Sm in K.
   destruct (Nat.eqb j k) eqn:E.
   + apply eqb_true in E. subst k. cbn [captureRow]. destruct (takeSlot _ _) eqn:A.
     * cbn [restoreRow]. rewrite unchanged_outside by (right;left;apply le_n). apply same_index.
     * apply unchanged_outside. right;left;apply le_n.
   + assert (D:j<k).
     { destruct (Nat.ltb j k) eqn:L;[apply le_bool,L|].
       apply less_true,le_bool in L. pose proof (both_way J L). subst. now rewrite self_equal in E. }
     cbn [captureRow]. destruct (takeSlot _ _);cbn [restoreRow];
       rewrite IH by assumption;[|reflexivity].
     rewrite other_index;[reflexivity|right;intro H;subst;now rewrite self_equal in E].
Qed.
Print Assumptions resolve_exact.
Print Assumptions shape_rejected.
Print Assumptions unchanged_outside.
Print Assumptions padding_at.

Lemma overwrite_twice old now :
 overwrite now (overwrite old now)=now.
Proof.
 destruct old as [j h prior],now as [k n [a b c d e]].
 unfold overwrite. cbn [attributes column spanRows]. rewrite !padding_only.
 reflexivity.
Qed.
Definition rowUpdate saved live r width :=
 restoreRow (captureRow saved r 0 width) r live.
Theorem undo_row_preserves_content f live r width i j :
 let restored:=rowUpdate f live r width i j in
 body (attributes restored)=body (attributes (live i j)) /\
 hostIndex (attributes restored)=hostIndex (attributes (live i j)) /\
 otherProperties (attributes restored)=otherProperties (attributes (live i j)).
Proof.
 unfold rowUpdate. destruct (Nat.eqb i r) eqn:I.
 - apply eqb_true in I. subst i. destruct (Nat.ltb j width) eqn:J.
   + rewrite padding_at by (try apply le_0_n;apply le_bool,J).
     destruct (takeSlot _ _);[unfold overwrite;rewrite padding_only|];repeat split.
   + rewrite unchanged_outside;[repeat split|right;right;apply le_bool,less_true,J].
 - rewrite unchanged_outside;[repeat split|left;intro H;subst;now rewrite self_equal in I].
Qed.
Theorem row_inverse f live r width :
 (forall j,j<width -> takeSlot (f r j) j=takeSlot (live r j) j) ->
 forall i j, rowUpdate live (rowUpdate f live r width) r width i j=live i j.
Proof.
 intros A i j. unfold rowUpdate. destruct (Nat.eqb i r) eqn:I.
 - apply eqb_true in I. subst i. destruct (Nat.ltb j width) eqn:J.
   + apply le_bool in J.
     rewrite !padding_at by (try apply le_0_n;exact J). rewrite A by exact J.
     destruct (takeSlot _ _);[apply overwrite_twice|reflexivity].
   + rewrite !unchanged_outside by (right;right;apply le_bool,less_true,J). reflexivity.
 - assert (D:i<>r) by (intro;subst;now rewrite self_equal in I).
   rewrite !unchanged_outside by now left. reflexivity.
Qed.
Definition sameSlots k saved current :=
 forall r, targetRow k=Some r ->
 forall j,j<expectedCols k ->
 takeSlot (cells saved r j) j=takeSlot (cells current r j) j.
Definition refreshed (d:Located) t := located (blockCount d) (firstPosition d) (Some t).
Lemma remains_target k d t saved a p :
 fits k d t -> fits k (refreshed d (applyShape (captureShape k saved a p) t))
                         (applyShape (captureShape k saved a p) t).
Proof.
 intros [L [_ [F [N [C R]]]]]. unfold fits. cbn [refreshed blockCount atRank firstPosition].
 unfold applyShape,captureShape. cbn [address shapeData]. destruct (targetRow k);cbn in *;auto 8.
Qed.
Theorem shape_roundtrip k saved live d a p selected same x y :
 fits k d live -> sameSlots k saved live ->
 let s:=captureShape k saved a p in
 let t:=applyShape s live in
 exists back again inverse,
 shapeStep s d selected same x y=Some (t,back) /\
 shapeStep back (refreshed d t) false false 0 0=Some (again,inverse) /\
 sameData again live.
Proof.
 intros F S s t.
 assert (R:resolveTarget k d true false=Some live) by (apply resolve_exact;auto).
 assert (Q:resolveTarget k (refreshed d t) true false=Some t).
 { apply resolve_exact. split;[reflexivity|]. split;[reflexivity|]. now apply remains_target. }
 set (u:=if orb selected same then x else a).
 set (v:=if orb selected same then y else p).
 exists (captureShape k live u v),(applyShape (captureShape k live u v) t),
        (captureShape k t u v).
 split.
 - unfold shapeStep. change (address s) with k. rewrite R. reflexivity.
 - split.
   + unfold shapeStep. cbn [captureShape address]. now rewrite Q.
   + unfold sameData,t,s,applyShape,captureShape. cbn [address shapeData].
     destruct (targetRow k) as [r|] eqn:A.
     * split;[reflexivity|]. split;[reflexivity|]. intros i j. apply row_inverse. exact (S r A).
     * destruct live as [[f h w style] id contents]. repeat split.
Qed.
Print Assumptions undo_row_preserves_content.
Print Assumptions shape_roundtrip.
