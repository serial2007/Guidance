(* Range direction is relevant to history. It has no authority to
   change the destination grammar or the chosen public data. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank
 Balance Selection Restriction Damage Kernel ClipboardPolicyProgram.
Require Bridge ReceiptSelection ScopeProgram ClipboardReceipt ClipboardIngress OwnerReplay PageSplice.

Theorem direction {A:Type} (read:nat->nat->A) a b :
 ordered read a b=ordered read b a.
Proof.
 unfold ordered,lowerEdge,upperEdge.
 destruct (Nat.leb a b) eqn:P,(Nat.leb b a) eqn:Q;try reflexivity.
 - apply le_bool in P,Q. now rewrite (both_way P Q).
 - destruct (Bridge.le_choice a b) as [K|K];apply le_bool in K;congruence.
Qed.
Definition body (lookup:nat->nat->Host) :=
 ordered (fun a z=>bodyMode (lookup a z) a z).
Theorem same_mode lookup a b:body lookup a b=body lookup b a.
Proof. apply direction. Qed.
Lemma through_one z x pre rest:
 through z (pre++(x,false)::rest)=true ->
 (forall s k,ReceiptSelection.member (s,k) pre ->s<=z) ->z<x.
Proof.
 induction pre as [|[s k] t IH];intros T L;cbn [through app] in T.
 - destruct (Nat.leb x z) eqn:E;[discriminate|apply PageSplice.opposite,E].
 - rewrite (proj1 (le_bool _ _) (L s k (or_introl eq_refl))) in T.
   apply andb_iff in T as [_ T]. apply IH;[assumption|intros u v V;apply (L u v);now right].
Qed.
Theorem span_iff a z ranges :
 within a z ranges=true <->
 exists l r,ReceiptSelection.member (l,r) ranges /\ l<=a /\ a<=z /\ z<=r.
Proof.
 induction ranges as [|[l r] t IH].
 - split;[discriminate|intros [i [j [F _]]];contradiction].
 - cbn [within ReceiptSelection.member].
   destruct (ScopeProgram.inside a z l r) eqn:K.
   + unfold ScopeProgram.inside in K. rewrite !andb_iff,<-!le_bool in K.
     split;[intro;exists l,r;tauto|reflexivity].
   + cbn [orb]. rewrite IH. split.
     * intros [i [j [F Z]]]. exists i,j. auto.
     * intros [i [j [[M|M] Z]]];[|exists i,j;auto].
       injection M as -> ->. exfalso. unfold ScopeProgram.inside in K.
       destruct Z as [X [Y U]]. apply le_bool in X,Y,U. now rewrite X,Y,U in K.
Qed.
Theorem partial_span h a z :
 preview h=false ->a<z ->literal h=false ->bodyMode h a z=true ->
 exists l r,ReceiptSelection.member (l,r) (ranges h) /\ l<=a /\ z<=r.
Proof.
 unfold bodyMode. intros X L P. rewrite X,P. destruct (rectangle h);[discriminate|].
 destruct (Nat.eqb a z) eqn:E.
 - apply eqb_true in E. subst. exfalso. exact (Bridge.no_cycle L).
 - destruct (Nat.leb _ _);[discriminate|].
   intro H. apply span_iff in H as [l [r [M [A [_ Z]]]]]. exists l,r. auto.
Qed.
Lemma bits a b:sameBit a b=true <->a=b.
Proof. destruct a,b;intuition discriminate. Qed.
Lemma nums a b:Nat.eqb a b=true <->a=b.
Proof. split;[apply eqb_true|intro E;now rewrite E,self_equal]. Qed.
Lemma all_fields a b:sameObject a b=true <->a=b.
Proof.
 unfold sameObject. rewrite !andb_iff,nums,!bits,!OwnerReplay.equal_iff.
 destruct a,b;cbn;intuition congruence.
Qed.
Lemma ordered_objects xs ys:sameObjects xs ys=true <->xs=ys.
Proof.
 revert ys. induction xs as [|x t IH];intros [|y u];try solve [intuition discriminate|now split].
 cbn [sameObjects]. rewrite andb_iff,all_fields,IH. intuition congruence.
Qed.
Theorem same_row x y:disagrees x y=false <->x=y.
Proof.
 unfold disagrees. rewrite !ClipboardReceipt.off,!ClipboardReceipt.on,
 ClipboardIngress.same_field,OwnerReplay.equal_iff,nums,!bits,ordered_objects.
 destruct x,y;cbn;intuition congruence.
Qed.
Theorem complete_offer xs ys:sameContent xs ys=true <-> xs=ys.
Proof.
 revert ys. induction xs as [|x t IH];intros [|y u];try solve [intuition discriminate|now split].
 cbn [sameContent]. destruct (disagrees x y) eqn:D.
 - split;[discriminate|intro H;injection H as E _;apply same_row in E;congruence].
 - apply same_row in D. rewrite IH. intuition congruence.
Qed.
Print Assumptions same_mode.
Print Assumptions partial_span.
Print Assumptions complete_offer.
