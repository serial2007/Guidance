(* A piece writer advances through a changing prefix, while the range
   builder uses offsets in the old document. A retained unit before
   each subsequent change is enough to equate their two seam checks.
   The unit may itself be CR, LF, or half of a surrogate. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Kernel Native Operations Rendering StringEditor NativeEdit
 Rank Balance Selection Restriction Damage Reload Edges SourceCall.

Lemma farther x s k : seam (x::s) (S (S k))=seam s (S k).
Proof.
 unfold seam. replace (S (S k)-1) with (S k) by (cbn;now destruct k).
 replace (S k-1) with k by (cbn;now destruct k).
 reflexivity.
Qed.

Lemma shift_cut prefix rest k :
 k<>0 -> seam (prefix++rest) (length prefix+k)=seam rest k.
Proof.
 intro L. induction prefix as [|x p IH];[reflexivity|].
 cbn [length app Nat.add].
 destruct (length p+k) as [|n] eqn:E;[destruct p;[contradiction|discriminate]|].
 now rewrite farther.
Qed.

Fixpoint apart (first:bool) p :=
 match p with
 | Tail _=>True
 | Change k _ _ t=>(first=true \/ length k<>0) /\ apart false t end.
Lemma separated_apart p : forall first,separated first p ->apart first p.
Proof.
 induction p;intros first H;[exact I|]. destruct H as [A [_ B]]. split;auto.
Qed.

Theorem transport_prefix p :
 apart false p -> forall x y,
 NativeEdit.legal (x++before p) (length x) p ->
 NativeEdit.legal (y++before p) (length y) p.
Proof.
 induction p as [r|k d v t IH];[now intros|].
 intros [[F|K] S] x y;[discriminate|].
 cbn [NativeEdit.legal before]. intros [A [B R]].
 assert (N:length k+length d<>0) by (destruct k;[contradiction|discriminate]).
 split.
 - rewrite shift_cut in A by exact K. now rewrite shift_cut.
 - split.
   + rewrite <-assoc in B|-*. rewrite shift_cut in B by exact N. now rewrite shift_cut.
   + rewrite !app_assoc in R|-*. rewrite <-!length_app in R|-*.
     exact (IH S _ _ R).
Qed.

Theorem change_prefix p :
 separated false p -> forall x y,
 NativeEdit.legal (x++before p) (length x) p ->
 NativeEdit.legal (y++before p) (length y) p.
Proof. intro H. exact (transport_prefix _ (separated_apart _ _ H)). Qed.

Fixpoint cleanInputs p :=
 match p with
 | Tail _=>True
 | Change _ _ v t=>scalarInput v=true /\ cleanInputs t
 end.
(* Maximum size immediately after any edit, including the final size.
   The initial size is checked separately. Temporary growth before a
   later deletion must be counted. *)
Fixpoint peak p :=
 match p with
 | Tail s=>length s
 | Change k _ v t=>length k+length v+Nat.max (length (before t)) (peak t)
 end.
Lemma peak_dest p : length (after p)<=peak p.
Proof.
 induction p as [tail|k d v t IH];[apply le_n|].
 cbn [after peak]. rewrite !length_app,assoc.
 apply plus_both;[apply le_n|]. eapply trans;[exact IH|].
 generalize (length (before t)),(peak t). clear.
 induction n as [|n IH];intros [|j];try apply le_0_n;[apply le_n|apply le_n_S,IH].
Qed.
Lemma max_size n a b limit :
 n+Nat.max a b<=limit <-> n+a<=limit /\ n+b<=limit.
Proof.
 destruct (Nat.leb a b) eqn:E.
 - apply le_bool in E. rewrite (max_forward E). split;[|tauto].
   intro H. split;[eapply trans;[apply plus_both;[apply le_n|exact E]|]|];exact H.
 - apply swap_order,le_bool in E. rewrite (max_reverse E). split;[|tauto].
   intro H. split;[|eapply trans;[apply plus_both;[apply le_n|exact E]|]];exact H.
Qed.
Theorem derive_private cap p :
 forall first prefix,
 separated first p ->
 NativeEdit.legal (prefix++before p) (length prefix) p ->
 length prefix+peak p<=cap ->
 cleanInputs p ->
 privateReady cap prefix p.
Proof.
 induction p as [r|k d v t IH];[now intros|].
 intros first prefix [_ [_ S]] [A [B R]] H [V C].
 cbn [peak] in H. rewrite !assoc,max_size in H. destruct H as [M T].
 cbn [before] in A,B,R. split.
 - unfold storeReady. rewrite <-app_assoc. rewrite length_app.
   split.
   + rewrite !length_app,!assoc. exact M.
   + rewrite <-app_assoc,length_app. split;[exact A|]. split;[exact B|exact V].
 - apply (IH false);try assumption.
   + rewrite !app_assoc in R. rewrite <-!length_app in R.
     exact (change_prefix t S _ _ R).
   + now rewrite !length_app,!assoc.
Qed.
Print Assumptions change_prefix.
Print Assumptions derive_private.
