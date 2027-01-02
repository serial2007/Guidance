(* Native.v comes from the bodies of RangeBuilder::replace, boundary and
   commit, as compiled from src/document/edit.h. None denotes a poisoned
   builder (or a negative argument), never a partially published document. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Native Operations StringEditor.

(* The seams are properties of the ORIGINAL source. The insertion payload
   is arbitrary. It may be larger, shorter, empty, or bad Markdown. *)
Fixpoint legal (s : Text) (base : nat) (p : Plan) : Prop :=
  match p with
  | Tail _ => True
  | Change keep old _ rest =>
    let a := base + length keep in
    let z := a + length old in
    seam s a = true /\ seam s z = true /\ legal s z rest
  end.
Fixpoint submitAll (s : Text) (base : nat) (p : Plan) acc : option Text :=
  match p with
  | Tail _ => nativeCommit s acc
  | Change keep old value rest =>
    let a := base + length keep in
    let z := a + length old in
    submitAll s z rest (nativeReplace s acc (Some a) (Some (length old)) value)
  end.

Lemma inside_original (prefix k x rest : Text) :
  permits (length prefix) (length (prefix ++ k ++ x ++ rest))
    (length prefix + length k) (length x)=true.
Proof.
  unfold permits. rewrite !length_app, (assoc (length prefix) (length k) (length x+length rest)).
  rewrite !le_plus, sub_plus, le_plus. reflexivity.
Qed.

(* Preserve the stream invariant after each replacement, before processing
   any later grant. out may contain changes of an arbitrary different size. *)
Theorem native_emit prefix k x rest out value :
  let s := prefix ++ k ++ x ++ rest in
  let a := length prefix + length k in
  let z := a + length x in
  seam s a=true -> seam s z=true ->
  nativeReplace s (Some (length prefix,out)) (Some a) (Some (length x)) value =
    Some (z, out ++ k ++ value).
Proof.
  cbn zeta. intros L R. unfold nativeReplace.
  rewrite inside_original, L, R. cbn [negb].
  rewrite sub_plus,drop_prefix,keep_prefix. reflexivity.
Qed.
Theorem native_batch p : forall prefix out,
  let s := prefix ++ before p in
  legal s (length prefix) p ->
  submitAll s (length prefix) p (Some (length prefix,out)) = Some (out ++ after p).
Proof.
  induction p as [suffix|k x v rest IH]; intros prefix out; cbn zeta.
  - cbn [submitAll nativeCommit before after]. now rewrite drop_prefix.
  - cbn [legal submitAll before after]. intros [L [R H]].
    rewrite (native_emit prefix k x (before rest) out v L R).
    specialize (IH ((prefix ++ k) ++ x) (out ++ k ++ v)).
    rewrite !length_app, <- !app_assoc in IH.
    now apply IH.
Qed.
Theorem native_all_edits p :
  legal (before p) 0 p ->
  submitAll (before p) 0 p (Some (0,[]))=Some (after p).
Proof. exact (native_batch p [] []). Qed.

(* Let n be the number of editable units remaining after pos. The
   notification may own the marker at the end only if it reaches it.
   Empty suffixes also occur on documents with no editable characters. *)
Definition notice (n count:nat) :=
  if noticeFits n count then Some (noticeUnits n count) else None.
Lemma notice_plain n count :
  Nat.leb count n = true -> notice n count = Some count.
Proof.
  unfold notice, noticeFits, noticeUnits. intro L. rewrite L.
  destruct count as [|x]; [reflexivity|].
  replace (S x-1) with x by (destruct x; reflexivity).
  assert (P : Nat.leb x n=true).
  { destruct n; [discriminate|]. apply Rendering.leb_step. exact L. }
  now rewrite P.
Qed.
Lemma notice_marker n : notice n (S n) = Some n.
Proof.
  unfold notice, noticeFits, noticeUnits.
  replace (S n-1) with n by (destruct n; reflexivity).
  assert (H: Nat.leb (S n) n=false) by (induction n; simpl; auto).
  rewrite H, Rendering.leb_refl. reflexivity.
Qed.
Definition notified n (includes:bool) := if includes then S n else n.

Lemma not_beyond_start a r : Nat.ltb (a+r) a=false.
Proof. induction a; simpl; auto. Qed.
Lemma cancel_middle a b r : a+(b+r)-b=a+r.
Proof. rewrite assoc,(comm a b),<-assoc,sub_plus. reflexivity. Qed.
Lemma self_equal n : Nat.eqb n n=true.
Proof. induction n; simpl; auto. Qed.
Lemma marker_if_terminal count rest marker :
  (marker=true -> rest=0) ->
  noticeFits (count+rest) (notified count marker)=true /\
  noticeUnits (count+rest) (notified count marker)=count.
Proof.
  intros T. assert (H : notice (count+rest) (notified count marker)=Some count).
  { destruct marker.
    - rewrite (T eq_refl),<-plus_n_O. apply notice_marker.
    - apply notice_plain. apply le_plus. }
  unfold notice in H. destruct (noticeFits _ _); [|discriminate].
  injection H as H. auto.
Qed.

(* Imported InputRange::editableExtent handles old and new terminal
   markers independently. All four forms map to precisely the same edit. *)
Theorem native_extent_exact a n k r oldMarker newMarker :
  (oldMarker=true -> r=0) -> (newMarker=true -> r=0) ->
  nativeExtent (Some (a+(n+r))) (Some (a+(k+r))) (Some a)
     (Some (notified n oldMarker)) (Some (notified k newMarker)) =
  Some (n,k).
Proof.
  intros O N. unfold nativeExtent.
  rewrite !not_beyond_start,!sub_plus.
  destruct (marker_if_terminal n r oldMarker O) as [A B].
  destruct (marker_if_terminal k r newMarker N) as [C D].
  rewrite A,B,C,D. cbn [negb].
  rewrite !cancel_middle,self_equal. reflexivity.
Qed.

(* The caller supplies no verified patch. Lower the native notification,
   capture exactly the added units and execute the imported builder. *)
Definition throughNative src screen pos removed added :=
  match nativeExtent (Some (length src)) (Some (length screen)) pos removed added with
  | Some (n,k) =>
      let i := match pos with Some v=>v | None=>0 end in
      nativeCommit src (nativeReplace src (Some (0,[])) pos (Some n)
                        (selected screen i k))
  | None => None
  end.
