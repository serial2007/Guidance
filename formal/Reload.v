(* No input patch or diff algorithm is trusted. If an arbitrary list
   passes the native checks, its private piece edits reconstruct the
   independently supplied external text exactly, even with repetitions.
   A failed sharing attempt cannot change the chosen external spelling. *)
From Corelib Require Import Lists.ListDef.
Require Import Kernel EditRender Operations Rendering StringEditor NativeEdit IndexedRows
  Anchor Selection Pieces Damage.
Set Implicit Arguments.
Lemma concat_firstn (s:Text) : forall a n,
  firstn (a+n) s=firstn a s ++ selected s a n.
Proof.
  induction s as [|x s IH];intros [|a] n;try reflexivity.
  - destruct n;reflexivity.
  - cbn [firstn app Nat.add]. now rewrite IH.
Qed.
Lemma concat_skipn (s:Text) : forall a n,
  skipn a s=selected s a n ++ skipn (a+n) s.
Proof.
  induction s as [|x s IH];intros [|a] n.
  - destruct n;reflexivity.
  - destruct n;reflexivity.
  - symmetry. apply take_drop.
  - exact (IH a n).
Qed.
Lemma keep_length s n : Nat.leb n (length (s:Text))=true -> length (firstn n s)=n.
Proof.
  revert s. induction n;intros [|x s];simpl;try discriminate;auto.
Qed.
Lemma consumed s n : Nat.leb n (length (s:Text))=true ->
  length (skipn n s)=length s-n.
Proof.
  revert s. induction n;intros [|x s];simpl;try discriminate;auto.
Qed.
Definition frontier (old new:Text) x y := firstn y new ++ skipn x old.
Lemma advance_kept old new x y a b :
  Nat.leb x a=true -> Nat.leb y b=true ->
  selected old x (a-x)=selected new y (b-y) ->
  frontier old new x y=frontier old new a b.
Proof.
  intros X Y K. unfold frontier.
  pose proof (concat_firstn new y (b-y)) as L. rewrite (split_order _ _ Y) in L.
  pose proof (concat_skipn old x (a-x)) as R. rewrite (split_order _ _ X) in R.
  now rewrite R,L,K,app_assoc.
Qed.
Lemma advance_write (old new:Text) a b n k :
  Nat.leb (a+n) (length old)=true -> Nat.leb (b+k) (length new)=true ->
  splice (frontier old new a b) b n (selected new b k) =
    frontier old new (a+n) (b+k).
Proof.
  intros O N. unfold frontier. rewrite concat_firstn.
  rewrite (concat_skipn old a n).
  pose proof (keep_length new b (leb_chain _ _ _ (le_plus _ _) N)) as B.
  assert (C : length (selected old a n)=n).
  { unfold selected. apply keep_length.
    rewrite consumed;[now apply suffix_fits|exact (leb_chain _ _ _ (le_plus _ _) O)]. }
  pose proof (write_exact (firstn b new) (selected old a n) (skipn (a+n) old) (selected new b k)) as W.
  now rewrite B,C in W;rewrite W,app_assoc.
Qed.
Lemma advance_same old new a b n k :
  selected old a n=selected new b k ->
  frontier old new a b = frontier old new (a+n) (b+k).
Proof.
  intro S. unfold frontier. rewrite (concat_firstn new b k), (concat_skipn old a n).
  now rewrite S,app_assoc.
Qed.
Theorem private_result old new allowed ds : forall x y out,
  applyDeltas old new allowed ds x y (frontier old new x y)=Some out ->
  out=new.
Proof.
  induction ds as [|[[[[a b] n] k]|] ds IH];intros x y out.
  - cbn [applyDeltas]. destruct (sameText _ _) as [T|];[|discriminate].
    intro H. injection H as H. rewrite <-H. unfold frontier. rewrite T. apply take_drop.
  - cbn [applyDeltas]. destruct (acceptsDelta _ _ _ _ _ _ _ _) eqn:V;[|discriminate].
    destruct (sameText _ _) as [K|];[|discriminate].
    unfold acceptsDelta in V. apply andb_iff in V. destruct V as [L R].
    apply andb_iff in L,R. destruct L as [X Y]. destruct R as [B _].
    apply andb_iff in B. destruct B as [O N].
    rewrite (advance_kept _ _ _ _ _ _ X Y K).
    destruct (sameText _ _) as [E|E].
    + rewrite (advance_same _ _ _ _ _ _ E). apply IH.
    + destruct (allowed _ _ _ _);[|discriminate].
      rewrite (advance_write _ _ _ _ _ _ O N). apply IH.
  - discriminate.
Qed.
Theorem successful_reuse limit old new allowed ds out :
  nativeBatchUpdate limit old new allowed ds old=Some out -> out=new.
Proof.
  unfold nativeBatchUpdate. destruct (andb _ _);[|discriminate].
  exact (@private_result old new allowed ds 0 0 out).
Qed.

(* Logical effect of PieceText(text) when reuse fails. The new text
   comes from the validated external snapshot, not a GUI serializer. *)
Definition reloadPieces limit old new allowed ds :=
  match nativeBatchUpdate limit old new allowed ds old with
  | Some output => output
  | None => new
  end.
Theorem every_delta_list limit old new allowed ds :
  reloadPieces limit old new allowed ds=new.
Proof.
  unfold reloadPieces. destruct (nativeBatchUpdate _ _ _ _ _ _) as [out|] eqn:B.
  - exact (successful_reuse _ _ _ _ _ B).
  - reflexivity.
Qed.
Print Assumptions successful_reuse.
Print Assumptions every_delta_list.

(* Independent positive direction. Derive a list from an arbitrary
   sequence of edits and kept runs. A legal sequence takes the sharing
   branch itself. It never needs to reconstruct from the new snapshot. *)
Fixpoint instructions x y edits : list Delta :=
  match edits with
  | Tail _ => []
  | Change keep deleted added more =>
    let a:=x+length keep in let b:=y+length keep in
    Some (a,b,length deleted,length added) ::
      instructions (a+length deleted) (b+length added) more
  end.
Fixpoint executable (allow:Text->nat->nat->Text->bool) pre p : Prop :=
  match p with
  | Tail _ => True
  | Change k d v rest =>
    (d=v \/ allow (pre++k++d++before rest) (length pre+length k) (length d) v=true) /\
    executable allow (pre++k++v) rest
  end.
Lemma delta_in_bounds (p q k d v xs ys:Text) :
  acceptsDelta (length p) (length q) (length p+length k) (length q+length k)
    (length d) (length v) (length (p++k++d++xs)) (length (q++k++v++ys))=true.
Proof.
  unfold acceptsDelta. rewrite !length_app, !assoc, !sub_plus, !le_plus, self_equal.
  reflexivity.
Qed.
Lemma slice_next p k d xs :
  selected (p++k++d++xs) (length p+length k) (length d)=d.
Proof. rewrite app_assoc,<-length_app. apply copy_exact. Qed.
Theorem all_authorized allow p : forall l r, executable allow r p ->
  applyDeltas (l++before p) (r++after p) allow (instructions (length l) (length r) p)
    (length l) (length r) (r++before p)=Some (r++after p).
Proof.
  induction p as [tail|k d v rest IH];intros l r.
  - cbn [instructions before after applyDeltas]. rewrite !drop_prefix.
    destruct (sameText _ _); [reflexivity|contradiction].
  - cbn [executable instructions before after applyDeltas].
    intro ready. destruct ready as [A P]. rewrite delta_in_bounds.
    rewrite !sub_plus,!copy_exact,!slice_next.
    destruct (sameText k k);[|contradiction].
    specialize (IH (l++k++d) (r++k++v) P).
    rewrite !length_app,<- !app_assoc,!assoc in IH.
    destruct (sameText d v) as [E|E].
    + subst. exact IH.
    + destruct A as [D|A];[contradiction|]. rewrite A.
      pose proof (write_exact (r++k) d (before rest) v) as W.
      rewrite length_app,<- !app_assoc in W. now rewrite W.
Qed.
Print Assumptions all_authorized.

Definition soundRoot root := spelling root=Pieces.content root.
Definition libraryValid v := match v with None=>True | Some s=>soundRoot s end.
Definition fullRoot text rich (mixed:bool) := rootState text text rich (if mixed then text else []).
Theorem opened_root body rich : nativeLoad body rich=fullRoot body rich false.
Proof. reflexivity. Qed.
Theorem snapshot_reload limit old text rich saved mixed allowed ds :
  soundRoot old -> libraryValid saved ->
  nativeReload limit old text rich saved mixed allowed ds=fullRoot text rich mixed.
Proof.
  unfold nativeReload,soundRoot. intros B P.
  assert (Q :
    (if sameText (Pieces.content old) text then (Pieces.content old,spelling old)
     else (text,match nativeBatchUpdate limit (Pieces.content old) text allowed ds (spelling old) with
         | Some output => output | None => text end))=(text,text)).
  { rewrite B. destruct (sameText _ _) as [E|E]; [now rewrite E|].
    f_equal. apply every_delta_list. }
  destruct saved as [v|];[|rewrite Q;reflexivity].
  destruct (sameText (Pieces.content v) text) as [A|A];[|rewrite Q;reflexivity].
  destruct (sameText (Pieces.cache v) rich);[|rewrite Q;reflexivity].
  unfold libraryValid,soundRoot in P. now rewrite P,A.
Qed.
Print Assumptions snapshot_reload.
