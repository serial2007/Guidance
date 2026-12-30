(* Recovering a definition may remove a paragraph adjacent to an entire
   list. A parent's members need not be adjacent. Identity is the original
   list object, never the bullet, indentation, text, or last seen list.
   The Clang projection checks both capture passes, the local list map
   and the ordinary partial-list branch. Qt's ordered membership and
   fresh object allocation determine the naming of local groups. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering Rank Balance NativeEdit Restriction
               RefHistoryProgram RefHistory.
Import LocalLists.
Set Implicit Arguments.

Definition admitted pre post x :=
  safeItem x=true /\
    match groupKey x with None=>True | Some k=>
      has k (keys pre)=false /\ has k (keys post)=false
    end.
Fixpoint bounded pre post xs :=
  match xs with
  | []=>True
  | x::tail=>admitted pre post x /\ bounded pre post tail
  end.
Definition allKnown pre post seen :=
  forall k, has k seen=true -> localTo pre post k=true.
Lemma local_exact pre post k :
  localTo pre post k=true <->
  has k (keys pre)=false /\ has k (keys post)=false.
Proof. unfold localTo,crosses. destruct (has k _),(has k _);cbn;intuition discriminate. Qed.
Lemma remember pre post seen k :
  allKnown pre post seen -> localTo pre post k=true ->
  allKnown pre post (k::seen).
Proof.
  intros K A i. cbn [has]. destruct (Nat.eqb i k) eqn:H.
  - apply eqb_true in H. now subst.
  - apply K.
Qed.
Lemma recognized pre post xs : forall seen, allKnown pre post seen ->
  inspect pre post seen xs=true <-> bounded pre post xs.
Proof.
  induction xs as [|x xs IH];intros seen H;[cbn;tauto|].
  cbn [inspect bounded]. unfold admitted. destruct (safeItem x);[|intuition discriminate].
  destruct (groupKey x) as [k|].
  - destruct (has k seen) eqn:E.
    + pose proof (proj1 (local_exact pre post k) (H k E)). specialize (IH seen H). tauto.
    + pose proof (local_exact pre post k) as C. destruct (localTo pre post k) eqn:D.
      * specialize (IH (k::seen) (remember k H D)). tauto.
      * intuition discriminate.
  - specialize (IH seen H). tauto.
Qed.
Theorem no_partial_lists pre xs post :
  complete pre xs post=true <-> xs<>[] /\ bounded pre post xs.
Proof.
  assert (H:allKnown pre post []) by (intros k;discriminate).
  destruct xs as [|x xs];[cbn;intuition discriminate|].
  pose proof (recognized (x::xs) H) as E. unfold complete. intuition discriminate.
Qed.
Theorem outside_members pre post xs x k :
  member x xs -> groupKey x=Some k ->
  (has k (keys pre)=true \/ has k (keys post)=true) -> complete pre xs post=false.
Proof.
  intros M G E. destruct (complete pre xs post) eqn:C;[|reflexivity].
  apply no_partial_lists in C. destruct C as [_ B].
  assert (A:admitted pre post x).
  { induction xs as [|a rest IH];[contradiction|]. destruct B as [A B].
    destruct M as [->|M];auto. }
  unfold admitted in A. rewrite G in A. destruct A as [_ [K L]]. destruct E;congruence.
Qed.
Print Assumptions no_partial_lists.
Print Assumptions outside_members.

(* Lookup returns the index assigned on creation. Its inverse counts from
   the far end, so prepending newer keys cannot retarget an old item. *)
Fixpoint decode n (names:list nat) :=
  match names with []=>None | k::rest=>
    if Nat.eqb n (length rest) then Some k else decode n rest
  end.
Definition original names row :=
  match groupKey row with
  | None=>row
  | Some n=>assign row (decode n names)
  end.
Lemma lookup_bound k names n :
  lookup k names=Some n -> n<length names.
Proof.
  induction names as [|x xs IH];[discriminate|].
  cbn [lookup length]. destruct (Nat.eqb k x).
  - intro H. injection H as H. subst. apply le_n.
  - intro H. exact (le_S _ _ (IH H)).
Qed.
Lemma lookup_found k names : has k names=true -> exists n,lookup k names=Some n.
Proof.
  induction names as [|x xs IH];[discriminate|]. cbn [has lookup].
  destruct (Nat.eqb k x);[eauto|apply IH].
Qed.
Lemma decode_lookup k names n :
  lookup k names=Some n -> decode n names=Some k.
Proof.
  induction names as [|x xs IH];[discriminate|]. cbn [lookup decode].
  destruct (Nat.eqb k x) eqn:E;intro H.
  - apply eqb_true in E. injection H as H. subst. now rewrite self_equal.
  - pose proof (@lookup_bound k xs n H) as L.
    destruct (Nat.eqb n (length xs)) eqn:B;[|now apply IH].
    apply eqb_true in B. subst n. apply le_bool in L.
    change (Nat.ltb (length xs) (length xs)=true) in L. now rewrite never_self in L.
Qed.
Lemma decode_older k names shift n :
  lookup k names=Some n -> decode n (shift++names)=Some k.
Proof.
  intro H. induction shift as [|x xs IH];[now apply decode_lookup|].
  cbn [app decode]. destruct (Nat.eqb n (length (xs++names))) eqn:Q;[|assumption].
  pose proof (@lookup_bound k names n H) as L.
  assert (B:length names<=length (xs++names)).
  { rewrite length_app. clear. induction xs;cbn;auto using le_S,le_n. }
  apply eqb_true in Q. subst n. apply le_bool in B.
  apply le_bool in L. change (Nat.ltb (length (xs++names)) (length names)=true) in L.
  rewrite (less_false _ _ B) in L. discriminate.
Qed.
Theorem distinguish_parents a b names n :
  lookup a names=Some n -> lookup b names=Some n -> a=b.
Proof.
  intros A B. pose proof (@decode_lookup a names n A).
  pose proof (@decode_lookup b names n B). congruence.
Qed.
Print Assumptions distinguish_parents.

Lemma rebound x k names extra n :
  groupKey x=Some k -> lookup k names=Some n ->
  original (extra++names) (assign x (Some n))=x.
Proof.
  intros G M. unfold original. cbn [assign groupKey].
  rewrite (@decode_older k names extra n M). destruct x;cbn in G. now subst.
Qed.
Theorem closed_snapshot xs : forall names,
  let '(table,output):=restore names (capture names xs) in
  (exists extra, table=extra++names) /\ map (original table) output=xs.
Proof.
  induction xs as [|x xs IH];intro names.
  - split;[exists []|];reflexivity.
  - cbn [capture]. destruct (groupKey x) as [k|] eqn:X.
    + destruct (has k names) eqn:K.
      * specialize (IH names).
        destruct (restore names (capture names xs)) as [table output] eqn:T.
        destruct IH as [[extra E] H]. subst table.
        destruct (lookup_found k names K) as [n L].
        cbn [restore saved create]. rewrite X,L,T. cbn [map].
        rewrite H,(@rebound x k names extra n X L). split;[exists extra|];reflexivity.
      * specialize (IH (k::names)).
        destruct (restore (k::names) (capture (k::names) xs)) as [table output] eqn:T.
        destruct IH as [[extra E] H]. subst table.
        assert (L:lookup k (k::names)=Some (length names)) by (cbn [lookup];now rewrite self_equal).
        cbn [restore saved create]. rewrite X,T. cbn [map].
        rewrite H,(@rebound x k (k::names) extra (length names) X L).
        split;[exists (extra++[k]);now rewrite <-app_assoc|reflexivity].
    + specialize (IH names). destruct (restore names (capture names xs)) as [table output] eqn:T.
      destruct IH as [E H]. cbn [restore saved create]. rewrite X,T. cbn [map].
      split;[assumption|]. rewrite H. f_equal. destruct x;cbn in X. now subst.
Qed.
Definition recover xs :=
  let '(table,output):=restore [] (capture [] xs) in map (original table) output.
Theorem exact_groups xs : recover xs=xs.
Proof.
  unfold recover. pose proof (closed_snapshot xs []) as H.
  destruct (restore _ _). exact (proj2 H).
Qed.
(* This covers the two-step route through the scratch document as well
   as direct dependent snapshots. No special case for alternating list
   levels, consecutive empty items, or two equal numbered groups. *)
Theorem restore_twice l xs r :
  complete l xs r=true ->
  complete l (recover (recover xs)) r=true /\
  l++recover (recover xs)++r=l++xs++r.
Proof. now rewrite !exact_groups. Qed.
Theorem folded_and_replayed old live final :
  let plan:=RefHistory.Change [] (recover (recover old)) live (recover final) (End []) in
  let command:=register 0 0 plan in
  let undoResult:=replayParts command final in
  let redoResult:=replayParts (captureInverse 0 0 command final) undoResult in
  undoResult=old /\ redoResult=final.
Proof.
  cbn zeta. rewrite !exact_groups.
  pose proof (one_undo_one_redo (RefHistory.Change [] old live final (End []))) as H.
  cbn zeta in H. cbn [unitsAt choose app] in H.
  assert (N:forall xs:list Item, xs++[]=xs) by (induction xs;cbn;congruence).
  rewrite !N in H. exact (conj (proj1 H) (proj1 (proj2 H))).
Qed.
Print Assumptions exact_groups.
Print Assumptions folded_and_replayed.

(* A matching occurrence can be arbitrarily far after a child list or a
   prose continuation. Only its first item owns the QTextListFormat.
   Subsequent occurrences do not allocate additional native lists. *)
Fixpoint creations k entries :=
  match entries with
  | []=>0
  | e::more=>let count:=creations k more in
      match groupKey (saved e) with
      | None=>count
      | Some x=>if andb (create e) (Nat.eqb k x) then S count else count
      end
  end.
Theorem creates_once k xs : forall seen,
  creations k (capture seen xs)=
    if andb (has k (keys xs)) (negb (has k seen)) then 1 else 0.
Proof.
  induction xs as [|x xs IH];intro seen;[reflexivity|].
  cbn [capture keys]. destruct (groupKey x) as [u|] eqn:G.
  - destruct (has u seen) eqn:K;cbn [creations saved create has];rewrite G,IH;
    destruct (Nat.eqb k u) eqn:E;cbn [has];rewrite ?E.
    + apply eqb_true in E. subst k. rewrite K. now destruct (has u (keys xs)).
    + reflexivity.
    + apply eqb_true in E. subst k. rewrite K. now destruct (has u (keys xs)).
    + reflexivity.
  - cbn [creations saved]. now rewrite G,IH.
Qed.
Print Assumptions creates_once.

(* Equal block counts and equal glyphs do not identify two lists.
   Compare the first owner's rank relative to the window and all
   structural properties before inheriting the older block's style. *)
Import ReferenceFormat.
Lemma paragraph_roles a b c d e f :
  negb (orb (orb (orb (orb (orb (negb a) (negb b)) (negb c)) (negb d)) (negb e)) (negb f))=true
  <-> a=true /\ b=true /\ c=true /\ d=true /\ e=true /\ f=true.
Proof. destruct a,b,c,d,e,f;cbn;intuition discriminate. Qed.
Theorem compatible_roles present next oldStart base newStart size style indent task heading depth hr code :
  structure present next oldStart base newStart size style indent task heading depth hr code=true
  <-> present=next /\
      (present=false \/ (size=true /\ style=true /\ oldStart=base+newStart)) /\
      indent=true /\ task=true /\ heading=true /\ depth=true /\ hr=true /\ code=true.
Proof.
  pose proof (paragraph_roles indent task heading depth hr code) as F.
  unfold structure. destruct present,next;cbn [negb andb];try solve [intuition discriminate].
  - assert (N:Nat.eqb oldStart (base+newStart)=true <-> oldStart=base+newStart).
    { split;[apply eqb_true|intros ->;apply self_equal]. }
    destruct size,style,(Nat.eqb oldStart (base+newStart));cbn [negb orb];intuition discriminate.
Qed.
Theorem external_list_not_equivalent oldStart base newStart size style indent task heading depth hr code :
  oldStart<base ->
  structure true true oldStart base newStart size style indent task heading depth hr code=false.
Proof.
  intro L. destruct (structure _ _ _ _ _ _ _ _ _ _ _ _ _) eqn:C;[|reflexivity].
  apply compatible_roles in C. destruct C as [_ [[N|[_ [_ N]]] _]];[discriminate|].
  rewrite N in L. apply le_bool in L.
  change (Nat.ltb (base+newStart) base=true) in L. now rewrite not_beyond_start in L.
Qed.
Theorem preserves_local_binding compatible old fresh local :
  snd (retained compatible old fresh local)=local /\
  fst (retained compatible old fresh local)=(if compatible then old else fresh).
Proof. now destruct compatible. Qed.
Print Assumptions compatible_roles.
Print Assumptions preserves_local_binding.
