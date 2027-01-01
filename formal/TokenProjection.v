(* Selection, omission and style splitting of the literal and decoded
   channels. Each input occurrence can be used once on its own channel.
   Neither their relative order after interleaving nor the previous value
   of the marker is an input to reserve. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Selection Damage ScopeBoundaries SourceLex SourceMarkup TokenProgram TokenIsolation.
Definition amp raw:=any (Nat.eqb 38) raw.
Definition key base slots raw:=reserve base slots raw (entities raw) (amp raw).
Lemma no_decode s : amp s=false -> forall fuel,decode fuel s=s.
Proof.
 induction s as [|x s IH];intros A [|k];try reflexivity.
 unfold amp in A. cbn [any] in A. cbn [decode].
 destruct (Nat.eqb x 38) eqn:E;[apply eqb_true in E;subst;discriminate|].
 destruct (Nat.eqb 38 x);[discriminate|]. now rewrite IH.
Qed.
Inductive Interleave:Text->Text->Text->Prop:=
 | empty : Interleave [] [] []
 | ignoreL x l r s : Interleave l r s -> Interleave (x::l) r s
 | ignoreR x l r s : Interleave l r s -> Interleave l (x::r) s
 | plainL x l r s : Interleave l r s -> Interleave (x::l) r (x::s)
 | plainR x l r s : Interleave l r s -> Interleave l (x::r) (x::s).
Lemma accounted a b text :
 Interleave a b text -> within (a++b) text.
Proof.
 intro H. induction H;intro c;rewrite tally_join;[constructor| | | |];
   specialize (IHInterleave c);rewrite tally_join in IHInterleave;
   unfold tally in *;cbn [countIf];destruct (Nat.eqb c x);
   try rewrite <-plus_n_Sm;try assumption;auto using le_n_S,le_S.
 all:cbn [Nat.add];auto using le_n_S,le_S.
Qed.
Lemma together l r l' r' s t :
 Interleave l r s -> Interleave l' r' t -> Interleave (l++l') (r++r') (s++t).
Proof. intros H K. induction H;cbn [app];auto using Interleave. Qed.
Lemma entire s :Interleave s [] s /\ Interleave [] s s.
Proof. induction s;split;constructor;tauto. Qed.
Lemma unused l r:Interleave l r [].
Proof. induction l;[induction r|];constructor;assumption. Qed.

Definition alternatives raw:=if amp raw then entities raw else [].
Theorem decoder_budget raw retained :
 Interleave raw (alternatives raw) retained ->
 forall base slots rest,findText (key base slots raw)
    (retained++key base slots raw++rest)=Some (length retained).
Proof. intros H base slots rest. apply fresh. exact (accounted _ _ _ H). Qed.
Theorem raw_bound raw :Interleave raw (alternatives raw) raw.
Proof.
 pose proof (together _ _ _ _ _ _ (proj1 (entire raw)) (unused [] (alternatives raw))) as H.
 now rewrite !append_nil in H.
Qed.
Theorem entity_bound raw :Interleave raw (alternatives raw) (entities raw).
Proof.
 unfold alternatives. destruct (amp raw) eqn:A.
 - pose proof (together _ _ _ _ _ _ (unused raw []) (proj2 (entire (entities raw)))) as H.
   now rewrite append_nil in H.
 - unfold entities. rewrite no_decode by exact A. apply entire.
Qed.
Inductive Trimmed:Text->Text->Prop:=
 | none : Trimmed [] []
 | keep x s t : Trimmed s t -> Trimmed (x::s) (x::t)
 | hide x s t : Trimmed s t -> Trimmed (x::s) t.
Lemma trim_projection l r value :
 Interleave l r value -> forall view,Trimmed value view -> Interleave l r view.
Proof.
 intro I. induction I;intros view H;try (inversion H;subst;constructor;auto;fail).
Qed.
Theorem decoded_search raw base slots rendered tail :
 Trimmed (entities raw) rendered ->
 findText (key base slots raw) (rendered++key base slots raw++tail)=Some (length rendered).
Proof. intro H. apply decoder_budget. exact (trim_projection _ _ _ (entity_bound raw) _ H). Qed.
Theorem plain_search raw base slots rendered tail :
 Trimmed raw rendered ->
 findText (key base slots raw) (rendered++key base slots raw++tail)=Some (length rendered).
Proof. intro H. apply decoder_budget. exact (trim_projection _ _ _ (raw_bound raw) _ H). Qed.
Print Assumptions decoded_search.
Print Assumptions plain_search.
Print Assumptions decoder_budget.
