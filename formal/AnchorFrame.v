(* Isolate an outer link before invoking the label's own parser.
   A protected component consumes no bracket of its enclosing label
   and cannot start a second link across the join. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations SourceLex MathProgram SourceMarkup
 LocationLoop DelimiterLocation ImageSpelling TargetCodec
 CodePayload AttributeCodec LinkWireProgram AnchorWireProgram.

Definition noOpen s := headIs (Nat.eqb 91) s=false.
Definition stable s := forall depth tail,
 balanced 91 93 depth (s++tail)=bump (length s) (balanced 91 93 depth tail).
Definition noLink refs s := forall k,nestedAnchor k refs s=false.
Definition transfers s := forall refs rest, noOpen rest -> noLink refs rest ->
 noLink refs (s++rest).
Definition protectedLabel s := noOpen s /\ stable s /\ transfers s.

Lemma nothing : protectedLabel [].
Proof.
 split;[reflexivity|]. split;[|now intros refs rest L R].
 intros n t. cbn [app length]. now destruct (balanced _ _ _ _).
Qed.
Lemma stable_cat l r : stable l -> stable r -> stable (l++r).
Proof.
 intros L R n t. rewrite <-app_assoc,L,R,length_app.
 unfold bump. destruct (balanced _ _ _ _);[now rewrite StringEditor.assoc|reflexivity].
Qed.
Lemma open_cat l r : noOpen l -> noOpen r -> noOpen (l++r).
Proof. destruct l;auto. Qed.
Lemma merge l r : protectedLabel l -> protectedLabel r -> protectedLabel (l++r).
Proof.
 intros [L [A U]] [R [B V]]. split;[now apply open_cat|].
 split;[now apply stable_cat|]. intros refs t T X.
 rewrite <-app_assoc. apply U;[now apply open_cat|now apply V].
Qed.
Lemma balance_unit c depth rest :
 Nat.eqb c 92=false ->
 balanced 91 93 depth (c::rest)=
 if Nat.eqb c 93 then match depth with
    | 0=>Some 0 | S n=>bump 1 (balanced 91 93 n rest) end
 else bump 1 (balanced 91 93 (if Nat.eqb c 91 then S depth else depth) rest).
Proof. do 93 (destruct c as [|c];[intro;try discriminate;reflexivity|]). reflexivity. Qed.
Lemma flat_stable s : plainLabel s -> stable s.
Proof.
 induction s as [|c t IH];intro H;[exact (proj1 (proj2 nothing))|].
 destruct H as [A [B [C [_ R]]]]. apply (stable_cat [c] t);[|now apply IH].
 intros depth rest. cbn [app]. now rewrite balance_unit,A,B by exact C.
Qed.
Lemma unescaped c rest : Nat.eqb c 92=false ->
 skipn (escapedWidth (c::rest)) (c::rest)=rest.
Proof. do 93 (destruct c as [|c];[intro;try discriminate;reflexivity|]). reflexivity. Qed.
Lemma one c : Nat.eqb c 91=false -> Nat.eqb c 93=false ->
 Nat.eqb c 92=false -> Nat.eqb c 10=false -> Nat.eqb c 96=false -> protectedLabel [c].
Proof.
 intros A B C D T. split;[unfold noOpen;cbn [headIs];destruct (Nat.eqb 91 c) eqn:E;[apply eqb_true in E;subst;discriminate|reflexivity]|].
 split;[apply flat_stable;repeat split;auto|].
 intros refs rest R H [|k];[reflexivity|].
 unfold noOpen in R. cbn [app nestedAnchor].
 rewrite A,R,T,unescaped by assumption. destruct (Nat.eqb c 33);apply H.
Qed.
Definition flat s := plainLabel s /\ any (fun c=>Nat.eqb c 96) s=false.
Lemma flat_label s : flat s -> protectedLabel s.
Proof.
 induction s as [|c t IH];[intro;apply nothing|].
 intros [[A [B [C [D E]]]] X]. apply no_or in X as [F G].
 apply (merge [c] t);[now apply one|now apply IH].
Qed.
Lemma flat_cat l r : flat l -> flat r -> flat (l++r).
Proof.
 intros [L A] [R B]. split;[now apply safe_join|].
 rewrite CodePayload.any_cat,A,B. reflexivity.
Qed.

Lemma complete_label s : protectedLabel s ->
 forall tail,balanced 91 93 0 (s++93::tail)=Some (length s).
Proof.
 intros [_ [S _]] t. rewrite S. change (Some (length s+0)=Some (length s)).
 now rewrite <-plus_n_O.
Qed.
Lemma no_children s : protectedLabel s -> forall refs,noLink refs s.
Proof.
 intros [_ [_ T]] refs. specialize (T refs [] eq_refl ltac:(now intros [|k])).
 now rewrite ScopeBoundaries.append_nil in T.
Qed.
Theorem outer_link label path title refs prior rest :
 protectedLabel label ->
 let wire:=wrapLink label path title in
 nextToken refs prior (wire++rest)=take (length wire) (LinkText label path title).
Proof.
 intros L wire. destruct (admitted path title false) as [A T].
 set (target:=linkTarget path title false) in *.
 assert (Q:nextToken refs prior (wire++rest)=
  readLink refs false (label++93::40::target++41::rest)).
 { unfold wire,wrapLink. cbn [app]. rewrite <-app_assoc. cbn [app].
   rewrite <-app_assoc. reflexivity. }
 rewrite Q. unfold readLink. rewrite complete_label by assumption.
 rewrite keep_prefix.
 assert (X:forall xs:Text,skipn (S (length xs)) (xs++93::40::target++41::rest)=40::target++41::rest)
  by (induction xs;[reflexivity|exact IHxs]).
 rewrite X,exact_tail,T by assumption.
 rewrite (no_children _ L refs _). unfold target. rewrite decoded_anchor.
 cbn [negb andb]. f_equal. unfold wire,wrapLink. cbn [app length].
 rewrite !length_app. cbn [length]. rewrite length_app. cbn [length].
 now rewrite !succ,!zero.
Qed.
Print Assumptions outer_link.
