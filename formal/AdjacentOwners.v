(* Two touching owners have distinct grants in the frozen builder but
   no positive retained run between them. The subsequent raw stage sees
   one gap. Collapse only that zero-width boundary, never the grants. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Native Operations Rendering StringEditor NativeEdit
 Rank Balance Selection Restriction Damage Reload Edges SourceCall IntermediateSeams.

Definition put k d v p :=
 match p with
 | Change [] e w t=>Change k (d++e) (v++w) t
 | _=>Change k d v p end.
Fixpoint pack p :=
 match p with Tail r=>Tail r
 | Change k d v t=>put k d v (pack t) end.

Lemma input_append v : forall w,scalarInput v=true -> scalarInput w=true ->
 scalarInput (v++w)=true.
Proof.
 revert v. fix IH 1. intros [|x t] w;[now intros|].
 cbn [scalarInput app]. destruct (high x).
 - destruct t as [|y r];[discriminate|]. cbn [app].
   destruct (low y);[apply IH|discriminate].
 - destruct (low x);[discriminate|apply IH].
Qed.

Lemma packing p :
 before (pack p)=before p /\ after (pack p)=after p /\
 (forall a b, planRuns a b (pack p)=planRuns a b p) /\
 (cleanInputs p -> cleanInputs (pack p)) /\
 (forall s n,NativeEdit.legal s n p -> NativeEdit.legal s n (pack p)).
Proof.
 induction p as [r|k d v t [B [A [R [C L]]]]];[cbn;auto|].
 cbn [pack before after planRuns cleanInputs NativeEdit.legal].
 rewrite <-B,<-A. destruct (pack t) as [r|[|x xs] e w u].
 - cbn [put before after planRuns cleanInputs NativeEdit.legal] in *.
   split;[reflexivity|]. split;[reflexivity|]. split;[intros;now rewrite <-R|intuition].
 - cbn [put before after planRuns cleanInputs NativeEdit.legal app length] in *.
   split;[now rewrite <-app_assoc|]. split;[now rewrite <-app_assoc|]. split.
   + intros a b. now rewrite <-R,!length_app,!assoc,<-!plus_n_O.
   + split.
     * intros [V T]. destruct (C T) as [W U]. split;auto using input_append.
     * intros s n [X [Y T]]. destruct (L s _ T) as [_ [Z U]].
       rewrite <-plus_n_O in Z,U. rewrite length_app,assoc. auto.
 - cbn [put before after planRuns cleanInputs NativeEdit.legal] in *.
   split;[reflexivity|]. split;[reflexivity|]. split;[intros;now rewrite <-R|].
   split;[intros [H U];auto|]. intros s n [X [Y Z]]. split;[exact X|]. split;[exact Y|exact (L _ _ Z)].
Qed.

Fixpoint removals p :=
 match p with Tail _=>True | Change _ d _ t=>length d<>0 /\ removals t end.
Lemma spaced p : removals p -> separated true (pack p).
Proof.
 induction p as [r|k d v t IH];[now intros|].
 intros [D T]. specialize (IH T). cbn [pack].
 destruct (pack t) as [r|[|x xs] e w u];cbn [put separated] in *.
 - auto.
 - split;[auto|]. split;[left;destruct d;[contradiction|discriminate]|tauto].
 - destruct IH as [_ H]. split;[auto|]. split;[auto|]. split;[right;discriminate|exact H].
Qed.
Lemma packed_changes k d v t :
 1<=length (instructions 0 0 (pack (Change k d v t))).
Proof.
 cbn [pack]. destruct (pack t) as [r|[|x xs] e w u];apply le_n_S,le_0_n.
Qed.

Theorem raw_obligations capacity p :
 removals p -> NativeEdit.legal (before p) 0 p -> cleanInputs p ->
 peak (pack p)<=capacity ->
 let q:=pack p in
 before q=before p /\ after q=after p /\ planRuns 0 0 q=planRuns 0 0 p /\
 separated true q /\ NativeEdit.legal (before q) 0 q /\
 length (after q)<=capacity /\ privateReady capacity [] q.
Proof.
 intros R L C H q.
 destruct (packing p) as [B [A [K [V T]]]].
 assert (S:separated true q) by now apply spaced.
 assert (G:NativeEdit.legal (before q) 0 q) by (unfold q;rewrite B;auto).
 split;[exact B|]. split;[exact A|]. split;[apply K|].
 split;[exact S|]. split;[exact G|]. split;[exact (trans (peak_dest q) H)|].
 exact (derive_private capacity q true [] S G H (V C)).
Qed.
Print Assumptions packing.
Print Assumptions raw_obligations.

(* Zero-width insertions and empty recovery values can meet at the same
   point. No nonempty-erasure premise is needed for seam transport. *)
Lemma packed_apart p : apart true (pack p).
Proof.
 induction p as [r|k d v t IH];[exact I|]. cbn [pack].
 destruct (pack t) as [r|[|x xs] e w u];cbn [put apart] in *;
   intuition discriminate.
Qed.
Lemma right_max a b : b<=Nat.max a b.
Proof. revert b. induction a;intros [|n];try apply le_0_n;[apply le_n|apply le_n_S,IHa]. Qed.
Lemma left_max a b : a<=Nat.max a b.
Proof. revert b. induction a;intros [|n];try apply le_0_n;[apply le_n|apply le_n_S,IHa]. Qed.
Lemma max_increase a b c : b<=c ->Nat.max a b<=Nat.max a c.
Proof. intro H. apply max_up;[apply left_max|exact (trans H (right_max _ _))]. Qed.
Theorem packed_peak p : peak (pack p)<=peak p.
Proof.
 induction p as [r|k d v t IH];[apply le_n|].
 pose proof (proj1 (packing t)) as E. cbn [peak pack]. rewrite <-E.
 destruct (pack t) as [r|[|x xs] e w u].
 - apply plus_both;[apply le_n|now apply max_increase].
 - cbn [put peak app length Nat.add] in IH|-*. rewrite length_app,assoc,<-assoc.
   apply plus_both;[apply le_n|]. exact (trans IH (right_max _ _)).
 - apply plus_both;[apply le_n|now apply max_increase].
Qed.
Print Assumptions packed_peak.
