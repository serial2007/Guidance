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

(* Logical effect of PieceText(text) when reuse fails. The new text
   comes from the validated external snapshot, not a GUI serializer. *)
Definition reloadPieces limit old new allowed ds :=
  match nativeBatchUpdate limit old new allowed ds old with
  | Some output => output
  | None => new
  end.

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

Definition soundRoot root := spelling root=Pieces.content root.
Definition libraryValid v := match v with None=>True | Some s=>soundRoot s end.
Definition fullRoot text rich (mixed:bool) := rootState text text rich (if mixed then text else []).
