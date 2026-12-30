(* Unlike the visible position index, each Atom carries the complete
   logical char format, including image and formula properties. The
   selected slice must preserve that pair at every retained position,
   regardless of how Qt partitions one logical run into fragments. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender ScopeProgram CellSpellingProgram.
Set Implicit Arguments.

Definition tagged (x:Fragment) : list Atom := map (tag (fst x)) (snd x).
Definition all (runs:list Fragment) := flat_map tagged runs.
Definition interval {A:Type} (a z:nat) (s:list A) :=
  firstn (z-a) (skipn a s).

Lemma firstn_map {A B:Type} (f:A->B) n s :
  map f (firstn n s)=firstn n (map f s).
Proof. revert s. induction n;intros [|x xs];cbn;auto. now rewrite IHn. Qed.
Lemma skipn_map {A B:Type} (f:A->B) n s :
  map f (skipn n s)=skipn n (map f s).
Proof. revert s. induction n;intros [|x xs];cbn;auto. Qed.
Lemma size_tag (f:Meta) s : length (map (tag f) s)=length s.
Proof. induction s;[reflexivity|]. cbn. now rewrite IHs. Qed.

Lemma strip_max a p : Nat.max a p-p=a-p.
Proof.
  revert a. induction p;intros [|a];cbn;try reflexivity.
  - exact (IHp 0).
  - now apply IHp.
Qed.
Lemma rel_diff a p z n :
  Nat.min z (p+n)-Nat.max a p=Nat.min (z-p) n-(a-p).
Proof.
  revert z a. induction p;intros [|z] [|a];cbn;try reflexivity;
  try apply IHp. exact (IHp z 0).
Qed.
Lemma diff_take {A:Type} (s:list A) a z :
  firstn (Nat.min z (length s)-a) (skipn a s)=interval a z s.
Proof.
  unfold interval. revert a z. induction s as [|x xs IH];intros [|a] [|z];cbn;try reflexivity.
  - now destruct (z-a).
  - f_equal. specialize (IH 0 z). cbn in IH. destruct z;[reflexivity|]. destruct xs;exact IH.
  - now apply IH.
Qed.
Lemma guard_drop {A:Type} (s:list A) p q :
  (if Nat.ltb p q then firstn (q-p) s else [])=firstn (q-p) s.
Proof.
  revert p. induction q;intros [|p];try reflexivity. exact (IHq p).
Qed.
Theorem one_fragment a z p x :
  clip a z p x=interval (a-p) (z-p) (tagged x).
Proof.
  destruct x as [f s]. unfold clip,tagged. cbn [fst snd].
  rewrite firstn_map,skipn_map,guard_drop,rel_diff,strip_max.
  rewrite <- (size_tag f s).
  now apply diff_take.
Qed.


Lemma cat_interval {A:Type} a z (l r:list A) :
  interval a z (l++r)=interval a z l++interval (a-length l) (z-length l) r.
Proof.
  unfold interval. revert a z.
  induction l as [|x l IH];intros [|a] [|z];cbn;try reflexivity.
  - now destruct (z-a).
  - f_equal. destruct z;[reflexivity|exact (IH 0 (S z))].
  - now apply IH.
Qed.
Lemma offset_sub a p n : a-(p+n)=a-p-n.
Proof. revert a. induction p;intros [|a];cbn;auto. Qed.
Theorem exact_fragments a z p runs :
  emitRange a z p runs=interval (a-p) (z-p) (all runs).
Proof.
  revert p. induction runs as [|[f s] rest IH];intro p.
  - unfold interval. cbn [emitRange all flat_map].
    destruct (a-p);cbn [skipn];destruct (_-_);reflexivity.
  - cbn [emitRange all flat_map snd]. rewrite one_fragment,IH,cat_interval,!offset_sub.
    unfold tagged. cbn [snd fst]. rewrite size_tag. reflexivity.
Qed.

(* Give the subrange directly as an arbitrary list of semantic units,
   with arbitrary preceding and following units in the same cell. *)
Lemma exact_slice {A:Type} (l x r:list A) :
  interval (length l) (length l+length x) (l++x++r)=x.
Proof.
  unfold interval.
  assert (cut: forall (p q:list A), skipn (length p) (p++q)=q).
  { induction p;intros;[reflexivity|]. apply IHp. }
  assert (width:forall i j, i+j-i=j).
  { induction i;intro j;cbn;[now destruct j|now apply IHi]. }
  rewrite cut,width. induction x;[reflexivity|]. cbn. now rewrite IHx.
Qed.
Lemma add_base p n : p+n-p=n.
Proof. induction p;cbn;[now destruct n|assumption]. Qed.
Theorem exact_narrow a z lo hi p runs pre value tail :
  inside a z lo hi=true ->
  a=p+length pre -> z=p+(length pre+length value) ->
  all runs=pre++value++tail ->
  narrow a z lo hi p runs=Some value.
Proof.
  intros I A Z E. unfold narrow.
  now rewrite I,exact_fragments,A,Z,!add_base,E,exact_slice.
Qed.

(* A declaration may cover only part of a run, even when both cells
   display U+FFFC. No styled/object unit is replaced by plain text.
   Quantification over pre and tail makes the claim independent of how
   many other styles or objects share the same field. *)
Theorem object_in_field a z lo hi p runs pre tail mono props visible :
  let f:=meta false true true mono props in
  inside a z lo hi=true ->
  a=p+length pre -> z=p+(length pre+1) ->
  all runs=pre++(f,visible)::tail ->
  narrow a z lo hi p runs=Some [(f,visible)] /\
  dispatch f=TeX /\ properties f=props.
Proof.
  intros f I A Z E. split;[|now split].
  exact (@exact_narrow a z lo hi p runs pre [(f,visible)] tail I A Z E).
Qed.
Theorem other_kinds formula_ fixed props :
  dispatch (meta true false formula_ fixed props)=Ruby /\
  dispatch (meta false true false fixed props)=Picture /\
  dispatch (meta false false false true props)=CodeSpan /\
  dispatch (meta false false false false props)=Prose.
Proof. repeat split. Qed.
Print Assumptions exact_fragments.
Print Assumptions exact_narrow.
Print Assumptions object_in_field.
Print Assumptions other_kinds.
