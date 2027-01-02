(* Range direction is relevant to history. It has no authority to
   change the destination grammar or the chosen public data. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank
 Balance Selection Restriction Damage Kernel ClipboardPolicyProgram.
Require SemanticProjection SemanticProgram CapturedRows AuthoredFormat ClipboardOrigin FragmentState Bridge ReceiptSelection ScopeProgram ClipboardReceipt ClipboardIngress OwnerReplay PageSplice.

Definition body (lookup:nat->nat->Host) :=
 ordered (fun a z=>bodyMode (lookup a z) a z).

(* Alternative MIME streams may have different physical fragments.
   Compare the structure and values at every offset of the same field. *)
Definition signature r:=(home r,SemanticProjection.signature (content r)).
Definition complete r:=SemanticProjection.completeRow (content r).
Theorem same_row x y:disagrees x y=false <->
 signature x=signature y /\ complete x /\ complete y.
Proof.
 unfold disagrees,signature,complete. rewrite !ClipboardReceipt.off,!ClipboardReceipt.on,
 ClipboardIngress.same_field,SemanticProjection.one_row. intuition congruence.
Qed.
Theorem complete_offer xs ys:sameContent xs ys=true <->
 map signature xs=map signature ys /\
 SemanticProjection.completeRows (map content xs) /\
 SemanticProjection.completeRows (map content ys).
Proof.
 revert ys. induction xs as [|x t IH];intros [|y u];try solve [intuition discriminate|now repeat split].
 cbn [sameContent map SemanticProjection.completeRows]. rewrite SemanticProjection.parts.
 destruct (disagrees x y) eqn:D.
 - split;[discriminate|]. intro H.
   assert (K:disagrees x y=false) by (apply same_row;unfold complete;tauto). congruence.
 - apply same_row in D. unfold complete in D. rewrite IH. tauto.
Qed.
Lemma projection xs ys :
 map signature xs=map signature ys ->
 map home xs=map home ys /\
 map SemanticProjection.signature (map content xs)=map SemanticProjection.signature (map content ys).
Proof.
 revert ys. induction xs as [|x t IH];intros [|y u] E;try discriminate;[now split|].
 cbn [map] in E|-*. apply SemanticProjection.parts in E as [H T].
 destruct (IH _ T) as [X Y]. unfold signature in H. rewrite X,Y. split;congruence.
Qed.
Theorem typed_offer p xs ys html md k h :
 sameContent xs ys=true ->
 map content xs=CapturedRows.capture k true p html ->
 map content ys=CapturedRows.capture h true p md ->
 map home xs=map home ys /\
 map (CapturedRows.typed k true) html=map (CapturedRows.typed h true) md /\
 map (ClipboardOrigin.packetRow k) html=map (ClipboardOrigin.packetRow h) md.
Proof.
 intros G L R. apply complete_offer in G as [S [A B]].
 destruct (projection _ _ S) as [D E]. split;[exact D|].
 rewrite L,R in E. rewrite L in A. rewrite R in B.
 assert (N:length html=length md).
 { apply (f_equal (@length _)) in E.
   rewrite !ScopeBoundaries.map_length,!CapturedRows.capture_length in E. exact E. }
 assert (T:map (CapturedRows.typed k true) html=map (CapturedRows.typed h true) md).
 { destruct html as [|b bs].
   - destruct md;[reflexivity|discriminate].
   - apply (CapturedRows.across_dictionaries _ _ _ p);[exact N|].
     apply AuthoredFormat.all_attributes,SemanticProjection.all_rows.
     split;[exact E|]. split;[discriminate|auto]. }
 split;[exact T|exact (ClipboardOrigin.all_rows _ _ _ _ _ T)].
Qed.
