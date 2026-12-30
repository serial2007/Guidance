(* One interval, any physical row partition. Addresses are UTF-16 units.
   The separator belongs to the row on its left. Empty rows contribute
   no glyph but can contribute one selected separator. *)
From Corelib Require Import Lists.ListDef.
Require Import Kernel EditRender Operations Rendering NativeEdit Anchor Selection Restriction Paths Clipboard.
Set Implicit Arguments.
Definition clipped a b p :=
  let span:=if Nat.ltb a b then (a,b) else (0,0) in contains (fst span) (snd span) p.
Lemma clipping a b p : clipped a b p=contains a b p.
Proof.
  unfold clipped. destruct (Nat.ltb a b) eqn:Z;[reflexivity|].
  unfold contains. destruct (Nat.leb a p) eqn:P, (Nat.ltb p b) eqn:Q;try reflexivity.
  unfold Nat.ltb in *. rewrite (leb_chain (S a) (S p) b P Q) in Z. discriminate.
Qed.
Lemma max_before a b p :
  Nat.leb (if Nat.ltb b a then a else b) p=andb (Nat.leb a p) (Nat.leb b p).
Proof.
  destruct (Nat.ltb b a) eqn:C.
  - assert (H : Nat.leb b a=true) by exact (leb_chain _ _ _ (leb_step _ _ (leb_refl b)) C).
    destruct (Nat.leb a p) eqn:P;[now rewrite (leb_chain _ _ _ H P)|reflexivity].
  - apply less_true in C. destruct (Nat.leb b p) eqn:P;
      [now rewrite (leb_chain _ _ _ C P)|now destruct (Nat.leb a p)].
Qed.
Lemma min_after a b p :
  Nat.ltb p (if Nat.ltb a b then a else b)=andb (Nat.ltb p a) (Nat.ltb p b).
Proof.
  destruct (Nat.ltb a b) eqn:C.
  - assert (H : Nat.leb a b=true) by exact (leb_chain _ _ _ (leb_step _ _ (leb_refl a)) C).
    unfold Nat.ltb. destruct (Nat.leb (S p) a) eqn:P;[now rewrite (leb_chain _ _ _ P H)|reflexivity].
  - apply less_true in C. unfold Nat.ltb. destruct (Nat.leb (S p) b) eqn:P;
      [now rewrite (leb_chain _ _ _ P C)|now destruct (Nat.leb (S p) a)].
Qed.
Definition boundsOf lo hi origin n := fst (nativeSlice lo hi origin (S n)).
Definition glyph lo hi origin n p :=
  let bounds:=boundsOf lo hi origin n in contains (fst bounds) (snd bounds) p.
Theorem slice_exact lo hi origin n p :
  glyph lo hi origin n p=andb (contains lo hi p) (contains origin (origin+n) p) /\
  snd (nativeSlice lo hi origin (S n))=contains lo hi (origin+n).
Proof.
  unfold glyph,boundsOf,nativeSlice. rewrite <-plus_n_Sm.
  replace (S (origin+n)-1) with (origin+n) by (destruct (origin+n);reflexivity).
  split;[|reflexivity]. cbn [fst].
  change (clipped (if Nat.ltb origin lo then lo else origin)
       (if Nat.ltb hi (origin+n) then hi else origin+n) p=andb (contains lo hi p) (contains origin (origin+n) p)).
  rewrite clipping. unfold contains. rewrite max_before,min_after.
  now destruct (Nat.leb lo p),(Nat.leb origin p),(Nat.ltb p hi),(Nat.ltb p (origin+n)).
Qed.
Print Assumptions slice_exact.
Fixpoint pickUnits (test:nat->bool) (origin:nat) (xs:Text) : Text :=
  match xs with
  | [] => []
  | x::rest =>
    let next:=pickUnits test (S origin) rest in
    if test origin then x::next else next
  end.
Lemma pick_join test xs ys : forall i,
  pickUnits test i (xs++ys)=pickUnits test i xs++pickUnits test (i+length xs) ys.
Proof.
  induction xs as [|x xs IH]; intro i.
  - now rewrite <-plus_n_O.
  - cbn [pickUnits app length]. rewrite IH,<-plus_n_Sm. now destruct (test i).
Qed.
Lemma local_eq xs : forall test other i,
  (forall p, contains i (i+length xs) p=true -> test p=other p) ->
  pickUnits test i xs=pickUnits other i xs.
Proof.
  induction xs as [|x xs IH];intros test other i H;[reflexivity|].
  cbn [pickUnits]. rewrite (H i).
  - rewrite (IH test other (S i));[reflexivity|].
    intros p E. apply H. unfold contains in *.
    cbn [length]. rewrite <-plus_n_Sm. destruct (Nat.leb (S i) p) eqn:K;[|discriminate].
    rewrite (leb_chain _ _ _ (leb_step _ _ (leb_refl i)) K). exact E.
  - unfold contains,Nat.ltb. cbn [length]. rewrite leb_refl,<-plus_n_Sm.
    exact (le_plus i _).
Qed.
Fixpoint sliceRows lo hi i (xs:list Text) : Text :=
  match xs with
  | [] => []
  | x::rest =>
    let n:=length x in
    let sel:=nativeSlice lo hi i (S n) in
    let here:=pickUnits (glyph lo hi i n) i x in
    here ++ match rest with
            | [] => []
            | _::_ => (if snd sel then [LF] else []) ++ sliceRows lo hi (S (i+n)) rest
            end
  end.
Fixpoint spellRows (xs:list Text) : Text :=
  match xs with
  | [] => []
  | x::rest => x ++ match rest with [] => [] | _::_ => LF::spellRows rest end
  end.
Theorem every_partition lo hi xs : forall i,
  sliceRows lo hi i xs = pickUnits (contains lo hi) i (spellRows xs).
Proof.
  induction xs as [|x xs IH]; intro i;[reflexivity|].
  cbn [sliceRows spellRows]. rewrite pick_join.
  assert (H : pickUnits (glyph lo hi i (length x)) i x=pickUnits (contains lo hi) i x).
  { apply local_eq. intros p K. rewrite (proj1 (slice_exact _ _ _ _ _)),K.
    now destruct (contains lo hi p). }
  rewrite H. destruct xs as [|y ys];[reflexivity|].
  rewrite (proj2 (slice_exact _ _ _ _ i)),IH.
  cbn [pickUnits]. now destruct (contains lo hi (i+length x)).
Qed.
Print Assumptions every_partition.
Lemma none_selected test xs : forall i,
  (forall p, contains i (i+length xs) p=true -> test p=false) ->
  pickUnits test i xs=[].
Proof.
  intros i H. rewrite (local_eq xs test (fun _=>false) i H).
  clear H. revert i. induction xs;intros;simpl;auto.
Qed.
Lemma all_selected xs : forall i,
  pickUnits (contains i (i+length xs)) i xs=xs.
Proof.
  intro i. rewrite (local_eq xs _ (fun _=>true) i (fun _ H=>H)).
  revert i. induction xs;intro j;cbn [pickUnits];[reflexivity|now rewrite IHxs].
Qed.
Theorem any_clip xs left selected right :
  spellRows xs=left++selected++right ->
  sliceRows (length left) (length left + length selected) 0 xs=selected.
Proof.
  intro S. rewrite every_partition,S,!pick_join.
  cbn [Nat.add]. rewrite all_selected.
  set (a:=length left). set (b:=a+length selected).
  assert (before:pickUnits (contains a b) 0 left=[]).
  { apply none_selected. intros p inside.
    change (Nat.ltb p a=true) in inside. unfold contains.
    assert (Z : Nat.leb a p=false).
    { destruct (Nat.leb a p) eqn:H;[|reflexivity]. now rewrite (less_false _ _ H) in inside. }
    now rewrite Z. }
  assert (after:pickUnits (contains a b) b right=[]).
  { apply none_selected. intros p inside. unfold contains in *.
    destruct (Nat.leb b p) eqn:H;[|discriminate].
    rewrite (less_false _ _ H). now destruct (Nat.leb a p). }
  rewrite before,after. cbn [app]. clear. induction selected;simpl;[reflexivity|].
  clear -IHselected. now rewrite IHselected.
Qed.
Print Assumptions any_clip.

(* An all-source selection can start/end in the middle of any two
   rows. Neither the glyph format nor a serializer is an input. *)
Theorem selected_source_mime xs left x right rich foreign :
  spellRows xs=left++x++right ->
  let raw:=sliceRows (length left) (length left+length x) 0 xs in
  let mime:=nativeClipboard true true rich raw foreign in
  plain mime=x /\ md mime=(if rich then Some x else None) /\
  html mime=None /\ internal mime=None.
Proof.
  intro H. cbn zeta. rewrite (any_clip _ _ _ _ H).
  destruct rich; repeat split.
Qed.
Print Assumptions selected_source_mime.
Theorem clipboard_refines any all rich raw foreign :
  nativeClipboard any all rich raw foreign=chooseMime any all rich raw foreign.
Proof. reflexivity. Qed.
Print Assumptions clipboard_refines.

Require Import StringEditor Damage DirectUpdate Functions.
(* Literal MIME branch followed by a paste in a linear text destination.
   Neither the source rows nor the destination have syntax preconditions.
   The text-flavor boundary supplies UTF-16 units, not formatted glyphs. *)
Definition useClipboard d text :=
  document (currentEnd d) (undoStack d) (redoStack d) text (composition d).
Theorem paste_selected_source rows left payload right rich foreign
    limit d l x r rev :
  payload<>EmptyString ->
  spellRows rows = left ++ units payload ++ right ->
  units (source d)=l++x++r ->
  focused d=choose rev (length l) (length l+length x) ->
  endpoints (source d) (length l) (length x)=true ->
  Nat.leb (length l+length x+length r) limit=true ->
  Nat.leb (length l+length r+size payload) limit=true ->
  let from:=length left in
  let stop:=from+size payload in
  let raw:=sliceRows from stop 0 rows in
  let copied:=nativeClipboard true true rich raw foreign in
  let before:=useClipboard d (asString (plain copied)) in
  let next:=invoke limit before PasteHere in
  currentEnd next=exactEnd d l r payload /\
  currentEnd (invoke limit next StepBack)=currentEnd d /\
  invoke limit (invoke limit next StepBack) StepForward=next.
Proof.
  intros Nonempty H T F E O N. cbn zeta.
  pose proof (proj1 (selected_source_mime _ _ _ _ rich foreign H)) as P.
  unfold size. rewrite P,exact_string.
  rewrite !implemented_request. cbn [send].
  set (copied:=useClipboard d payload).
  assert (C:change limit copied (focused copied) (clip copied)=exactCommit copied l r payload).
  { change (change limit copied (focused d) payload=exactCommit copied l r payload).
    rewrite F. exact (legal_edit_commits copied l x r payload rev limit T E O N). }
  assert (R:paste limit copied (focused copied)=exactCommit copied l r payload).
  { unfold paste. destruct payload;[contradiction|exact C]. }
  rewrite R. repeat split.
Qed.
Print Assumptions paste_selected_source.
