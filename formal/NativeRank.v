(* Linear oracle: inspect every earlier row in source order. Use neither
   the node's saved rank nor any subtree eligibility or skip conditions.
   Compare to the concrete, rank-relative C++ control flow in RankProgram. *)
Require Import Kernel EditRender Operations Rendering StringEditor NativeEdit
  Selection Restriction Rank FenceLookup RankProgram.
Set Implicit Arguments.
Fixpoint linear t base low : option nat :=
  match t with
  | Leaf => None
  | Node l _ b r =>
    let mid:=base+nodes l in
    match linear l base low with
    | Some i => Some i
    | None => if b then if Nat.leb low mid then Some mid else linear r (S mid) low
              else linear r (S mid) low
    end
  end.
Lemma plus_one n : n+1=S n.
Proof. rewrite <-plus_n_Sm,<-plus_n_O. reflexivity. Qed.
Lemma size_step l i b r : nodes (Node l i b r)=S (nodes l)+nodes r.
Proof. cbn [nodes]. now rewrite plus_one. Qed.
Lemma right_end base l i b r :
  base+nodes (Node l i b r) = S (base+nodes l)+nodes r.
Proof. now rewrite size_step,assoc,<-plus_n_Sm. Qed.
Lemma no_suffix t : forall base low,
  Nat.leb (base+nodes t) low=true -> linear t base low=None.
Proof.
  induction t as [|l L i b r R];intros base low H;[reflexivity|].
  rewrite right_end in H.
  pose proof (leb_chain _ _ _ (le_plus _ _) H) as K.
  pose proof (leb_chain _ _ _ (leb_step _ _ (leb_refl _)) K) as P.
  cbn [linear]. rewrite (L _ _ P), (R _ _ H).
  assert (N: Nat.leb low (base+nodes l)=false).
  { destruct (Nat.leb low (base+nodes l)) eqn:B; [|reflexivity].
    pose proof (leb_chain _ _ _ K B) as A.
    pose proof (less_false _ _ (leb_refl (base+nodes l))) as F. unfold Nat.ltb in F.
    now rewrite A in F. }
  now rewrite N; destruct b.
Qed.
Lemma no_candidates t : possible t=false -> forall base low, linear t base low=None.
Proof.
  induction t as [|l L i b r R]; [reflexivity|]. cbn [possible linear].
  destruct (possible l),b,(possible r);try discriminate.
  intros. now rewrite (L eq_refl), (R eq_refl).
Qed.
Theorem ordered_lookup t : forall base low,
  nativeSearch t base low=linear t base low.
Proof.
  induction t as [|l L i b r R];intros base low;[reflexivity|].
  cbn [nativeSearch].
  destruct (Nat.leb (base+nodes (Node l i b r)) low) eqn:S.
  - symmetry. now apply no_suffix.
  - destruct (possible (Node l i b r)) eqn:P.
    2: { symmetry. now apply no_candidates. }
    cbn [negb linear]. rewrite L,R,plus_one.
    destruct (Nat.ltb low (base+nodes l)) eqn:K.
    + destruct (linear l base low);[reflexivity|].
      now destruct b,(Nat.leb low (base+nodes l)).
    + rewrite (no_suffix l _ _ (less_true _ _ K)).
      now destruct b,(Nat.leb low (base+nodes l)).
Qed.
Print Assumptions ordered_lookup.

(* Build the rank interval [base,base+nodes) directly from subtree
   counts. A single replacement cannot change this numbering. *)
Fixpoint number t base :=
  match t with
  | Leaf => Leaf
  | Node l _ b r =>
    let mid:=base+nodes l in
    Node (number l base) mid b (number r (S mid))
  end.
Lemma sizes t : forall base,
  levels (number t base)=levels t /\ leaves (number t base)=leaves t /\
  nodes (number t base)=nodes t /\ possible (number t base)=possible t.
Proof.
  induction t as [|l L i b r R]; intro base;[repeat split;reflexivity|].
  destruct (L base) as [A [B [C D]]]. destruct (R (S (base+nodes l))) as [U [V [W X]]].
  cbn [number levels leaves nodes possible]. rewrite A,B,C,D,U,V,W,X. repeat split;reflexivity.
Qed.
Lemma none_before t : forall base low, Nat.leb low base=true ->
  linear t base low=linear t base 0.
Proof.
  induction t as [|l L i b r R];intros base low H; [reflexivity|].
  pose proof (leb_chain _ _ _ H (le_plus base (nodes l))) as K.
  cbn [linear]. now rewrite K,(L _ _ H),(R _ _ (leb_step _ _ K)).
Qed.
Theorem linear_order t : forall base from,
  exhaustive (number t base) from=linear t base (match from with Some i=>i | None=>0 end).
Proof.
  induction t as [|l L i b r R];intros base from;[reflexivity|].
  cbn [number exhaustive linear]. rewrite L,!R. unfold chooseFirst.
  destruct from as [low|];[|now destruct (linear l base 0),b].
  cbn [allowed]. destruct (Nat.leb low (base+nodes l)) eqn:C.
  - rewrite (none_before r _ _ (leb_step _ _ C)). now destruct (linear l base low),b.
  - rewrite (no_suffix l _ _ (swap_order _ _ C)). now destruct b.
Qed.
Theorem search_result t base low :
  nativeSearch t base low=fst (seek (number t base) (Some low)).
Proof. now rewrite ordered_lookup,first_eligible,linear_order. Qed.

Lemma modify_shape t value : forall i,
  nodes (nativeModify t i value)=nodes t /\
  levels (nativeModify t i value)=levels t /\
  leaves (nativeModify t i value)=leaves t /\
  (balanced t -> balanced (nativeModify t i value)).
Proof.
  induction t as [|l L rank b r R];intro i;[repeat split|].
  cbn [nativeModify]. destruct (Nat.leb _ _);[auto|].
  destruct (Nat.eqb i (nodes l));[auto|].
  destruct (Nat.ltb i (nodes l)).
  - destruct (L i) as [A [B [C D]]]. cbn [balanced nodes levels leaves].
    rewrite A,B,C. intuition.
  - destruct (R (i-nodes l-1)) as [A [B [C D]]]. cbn [balanced nodes levels leaves].
    rewrite A,B,C. intuition.
Qed.
Lemma same_offset a b c : Nat.eqb (a+b) (a+c) = Nat.eqb c b.
Proof.
  induction a;[|exact IHa]. simpl. revert c. induction b; intros [|c];simpl;auto.
Qed.
Lemma right_offset a b c : Nat.ltb (a+b) (a+c) = Nat.ltb b c.
Proof. induction a;[reflexivity|exact IHa]. Qed.
Lemma forward_index i mid :
  Nat.eqb i mid=false -> Nat.ltb i mid=false -> exists r,i=S mid+r.
Proof.
  revert mid. induction i as [|i IH];intros [|mid];try discriminate.
  - intros. exists i. reflexivity.
  - intros H J. destruct (IH mid H J) as [r E]. exists r. now rewrite E.
Qed.
Lemma preceding i mid : Nat.ltb i mid=true -> Nat.ltb mid i=false.
Proof. intro H. exact (less_false _ _ (leb_chain _ _ _ (leb_step _ _ (leb_refl i)) H)). Qed.
Lemma earlier_bound i mid : Nat.ltb i mid=true -> Nat.leb mid i=false.
Proof. unfold Nat.ltb. revert mid. induction i;intros [|mid];simpl;try discriminate;auto. Qed.

Theorem update_relative t value : forall base i,
  Nat.leb (nodes t) i=false ->
  number (nativeModify t i value) base =
    changeOne (number t base) (base+i) value.
Proof.
  induction t as [|l L rank b r R]; intros base i U; [discriminate|].
  cbn [nativeModify]. rewrite U. cbn [number changeOne].
  rewrite same_offset,right_offset.
  destruct (Nat.eqb i (nodes l)) eqn:E; [reflexivity|].
  destruct (Nat.ltb i (nodes l)) eqn:A.
  - cbn [number]. rewrite (proj1 (modify_shape l value i)),(L _ _ (earlier_bound _ _ A)). reflexivity.
  - cbn [number]. destruct (forward_index _ _ E A) as [d D]. subst i.
    rewrite size_step in U.
    assert (cancel : forall a b c, Nat.leb (a+b) (a+c)=Nat.leb b c).
    { intros a b0 c. induction a;[reflexivity|exact IHa]. }
    rewrite cancel in U.
    replace (S (nodes l)+d-nodes l-1) with d.
    2: { change (d=S (nodes l+d)-nodes l-1). rewrite plus_n_Sm,sub_plus. destruct d;reflexivity. }
    rewrite (R _ _ U),assoc,<-plus_n_Sm. reflexivity.
Qed.

Theorem native_modify_and_pair t value base i low :
  balanced t -> Nat.leb (nodes t) i=false ->
  let next:=nativeModify t i value in
  balanced next /\ nodes next=nodes t /\
  nativeSearch next base low=linear next base low /\
  (forall j, base+i<>j ->
    lookupAt (number next base) j=lookupAt (number t base) j) /\
  updateVisits (number t base) (base+i)<=levels t /\
  snd (seek (number next base) (Some low))<=four (levels t) /\
  floorBound (levels t)<=leaves t.
Proof.
  intros B I. cbn zeta.
  destruct (modify_shape t value i) as [N [H [_ A]]].
  split;[auto|]. split;[assumption|]. split;[apply ordered_lookup|].
  split;[intros;rewrite (update_relative _ _ _ _ I);apply untouched_rank;assumption|].
  split.
  - rewrite <- (proj1 (sizes t base)). apply summary_update.
  - split;[|exact (height_bound (full_height t B))].
    pose proof (search_cost (number (nativeModify t i value) base) (Some low)) as S.
    rewrite (proj1 (sizes _ _)),H in S. exact S.
Qed.
Print Assumptions search_result.
Print Assumptions native_modify_and_pair.

Theorem pulls_bounded t : forall i, pulls t i<=levels t.
Proof.
  induction t as [|l L j b r R];intro i;[constructor|].
  cbn [pulls levels]. destruct (Nat.leb _ _);[apply le_0_n|].
  destruct (Nat.eqb _ _); [apply le_n_S,le_0_n|].
  destruct (Nat.ltb _ _);apply le_n_S.
  - exact (trans (L _) (max_l _ _)).
  - exact (trans (R _) (max_r _ _)).
Qed.
Lemma positive t from : 1<=snd (seek t from).
Proof.
  destruct t as [|l i b r];[constructor|].
  cbn [seek]. destruct (possible _);[|constructor].
  destruct (allowed _ _);[|apply le_n_S,le_0_n].
  unfold follow. destruct (fst _),b;apply le_n_S,le_0_n.
Qed.
Lemma possible_number t base : possible (number t base)=possible t.
Proof. exact (proj2 (proj2 (proj2 (sizes _ _)))). Qed.
Definition boundaryOK base low from :=
  match from with None=>Nat.leb low base=true | Some lower=>lower=low end.
Lemma exact_allowed base low from l :
  boundaryOK base low from ->
  allowed from (base+nodes l) = Nat.leb low (base+nodes l).
Proof.
  destruct from as [p|];cbn [boundaryOK allowed];intro E.
  - now rewrite E.
  - symmetry. exact (leb_chain _ _ _ E (le_plus base _)).
Qed.
Lemma exact_first t base low from :
  boundaryOK base low from ->
  fst (seek (number t base) from)=nativeSearch t base low.
Proof.
  intro E. rewrite first_eligible,linear_order,ordered_lookup.
  destruct from;[now rewrite E|symmetry;now apply none_before].
Qed.
Lemma total_cost t : forall base low from, boundaryOK base low from ->
  visits t base low <= snd (seek (number t base) from).
Proof.
  induction t as [|l L i b r R];intros base low from OK; [constructor|].
  cbn [visits]. destruct (Nat.leb _ _);[apply positive|].
  assert (P:=positive (number (Node l i b r) base) from).
  destruct (possible (Node l i b r)) eqn:A;[|exact P].
  cbn [number seek]. cbn [possible] in A|-*.
  rewrite !possible_number,A, (exact_allowed base low from l OK),plus_one.
  cbn [negb].
  destruct (Nat.leb low (base+nodes l)) eqn:Here.
  - unfold follow. rewrite (exact_first l _ _ _ OK).
    specialize (R (S (base+nodes l)) low None (leb_step _ _ Here)).
    specialize (L base low from OK).
    destruct (Nat.ltb low (base+nodes l)) eqn:Left.
    + destruct (nativeSearch l base low);[apply le_n_S;exact L|].
      destruct b; apply le_n_S;[exact L|exact (plus_both L R)].
    + rewrite ordered_lookup,(no_suffix _ _ _ (less_true _ _ Left)).
      destruct b;apply le_n_S;[apply le_0_n|apply plus_both;[apply le_0_n|exact R]].
  - assert (F : Nat.ltb low (base+nodes l)=false).
    { destruct (Nat.ltb low (base+nodes l)) eqn:E;[|reflexivity].
      assert (K:=leb_chain _ _ _ (leb_step _ _ (leb_refl low)) E).
      now rewrite K in Here. }
    rewrite F. cbn [step snd andb Nat.add]. apply le_n_S,R.
    destruct from as [m|];[exact OK|].
    unfold boundaryOK in OK. now rewrite (leb_chain _ _ _ OK (le_plus base _)) in Here.
Qed.

Lemma external_size t : leaves t=S (nodes t).
Proof.
  induction t as [|l L i b r R]; [reflexivity|].
  rewrite size_step. cbn [leaves]. now rewrite L,R,<-plus_n_Sm.
Qed.
Theorem exact_work t value n i base low :
  balanced t -> nodes t<=S n ->
  let next:=nativeModify t i value in
  exists h, floorBound h<=S (S n) /\
    pulls t i<=h /\ visits next base low<=four h /\
    nativeSearch next base low=linear next base low.
Proof.
  intros H N. cbn zeta. exists (levels t).
  split.
  - pose proof (height_bound (full_height t H)) as B.
    rewrite external_size in B. exact (trans B (le_n_S _ _ N)).
  - split; [apply pulls_bounded|]. split;[|apply ordered_lookup].
    pose proof (total_cost (nativeModify t i value) base low (Some low) eq_refl) as A.
    eapply trans;[exact A|].
    pose proof (search_cost (number (nativeModify t i value) base) (Some low)) as C.
    rewrite (proj1 (sizes _ _)), (proj1 (proj2 (modify_shape _ _ _))) in C. exact C.
Qed.
Print Assumptions exact_work.
