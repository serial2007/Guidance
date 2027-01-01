(* Structural commands, not text deletion. The coordinate system starts
   at the header (row zero). Arbitrary cell types include E text, styled
   fields, nested code, formulas, and identical neighbouring cells. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations NativeEdit Rank Balance GridCommandProgram.
Set Implicit Arguments.

Theorem selection_dispatch complex R C box :
  let fullRows:=Nat.eqb (height box) R in
  let fullCols:=Nat.eqb (width box) C in
  removePart true false complex Selection R C box =
    if complex then
      if fullRows then
        if fullCols then ClearGrid else CutCols (left box) (width box)
      else if fullCols then CutRows (top box) (height box) else Keep
    else Keep.
Proof.
  cbn zeta. unfold removePart. destruct complex,(Nat.eqb (height box) R),
     (Nat.eqb (width box) C);reflexivity.
Qed.
Theorem text_is_not_structural attached locked R C box :
  removePart attached locked false Selection R C box=Keep.
Proof. destruct attached,locked;reflexivity. Qed.
Theorem erase_disabled attached locked complex mode R C box :
  (attached=false \/ locked=true) ->
  removePart attached locked complex mode R C box=Keep.
Proof. destruct attached,locked;cbn;intuition discriminate. Qed.
Theorem toolbar_disabled i loading raw attached locked complex R C r c selected :
  (loading=true \/ raw=true \/ locked=true \/ attached=false) ->
  press i loading raw attached locked complex R C r c selected=Keep.
Proof.
  intros [E|[E|[E|E]]];subst;unfold press.
  - reflexivity.
  - now destruct loading.
  - now destruct loading,raw.
  - unfold checkedRemoval. destruct (orb _ _), (Nat.ltb i 7), (Nat.leb 4 i),
      (validGrid R C (effective complex r c selected));reflexivity.
Qed.
Theorem toolbar_actions complex R C r c selected :
  let call i:=press i false false true false complex R C r c selected in
  let box:=effective complex r c selected in
  call 0=AddRow r /\ call 1=AddRow (S r) /\
  call 2=AddCol c /\ call 3=AddCol (S c) /\
  call 4=(if validGrid R C box then if Nat.eqb (height box) R then ClearGrid else CutRows (top box) (height box) else Keep) /\
  call 5=(if validGrid R C box then if Nat.eqb (width box) C then ClearGrid else CutCols (left box) (width box) else Keep) /\
  call 6=(if validGrid R C box then ClearGrid else Keep).
Proof.
  cbn zeta. unfold press, checkedRemoval, removePart, wholeGrid.
  cbn [Nat.eqb Nat.leb Nat.ltb andb orb negb].
  cbn [Nat.sub]. rewrite <-!plus_n_Sm,<-!plus_n_O.
  destruct (validGrid R C (effective complex r c selected)), (Nat.eqb (height (effective complex r c selected)) R), (Nat.eqb (width (effective complex r c selected)) C);repeat split.
Qed.

(* A caret clipped by a deletion stays in the same grid. An exhausted
   dimension was dispatched to ClearGrid, which has no cell cursor. *)
Lemma min_upper a b : Nat.min a b<=b.
Proof. revert b. induction a;intros [|b];cbn;auto using le_0_n,le_n_S. Qed.
Theorem placed_after_delete pos count :
  0<count -> afterDelete pos count<count.
Proof.
  destruct count as [|n];intro H;[inversion H|]. unfold afterDelete,lt.
  replace (S n-1) with n by (destruct n;reflexivity). apply le_n_S,min_upper.
Qed.

Section Rectangle.
Variable A:Type.
Definition replaceAxis {B:Type} (items:list B) i n (value:list B) :=
  firstn i items ++ value ++ skipn (i+n) items.
Definition Grid:=list (list A).
Definition applyGrid op (blank:A) (columns:list nat) (g:Grid) :=
  match op with
  | Keep=>g
  | ClearGrid=>[]
  | AddRow i=>replaceAxis g i 0 [map (fun _=>blank) columns]
  | AddCol i=>map (fun row=>replaceAxis row i 0 [blank]) g
  | CutRows i n=>replaceAxis g i n []
  | CutCols i n=>map (fun row=>replaceAxis row i n []) g
  end.
Lemma axis_splice {B:Type} (pre cut after added:list B) :
  replaceAxis (pre++cut++after) (length pre) (length cut) added=pre++added++after.
Proof.
  unfold replaceAxis. rewrite <-length_app.
  assert (P:forall (l r:list B), firstn (length l) (l++r)=l).
  { induction l;intro r;[reflexivity|]. cbn. now rewrite IHl. }
  assert (S:forall (l r:list B), skipn (length l) (l++r)=r).
  { induction l;intro r;[reflexivity|apply IHl]. }
  now rewrite P,(app_assoc pre cut after),S.
Qed.
Theorem row_insert (pre after:Grid) blank (columns:list nat) :
  applyGrid (AddRow (length pre)) blank columns (pre++after)=
    pre++(map (fun _=>blank) columns)::after.
Proof. exact (axis_splice pre [] after [map (fun _=>blank) columns]). Qed.
Theorem row_delete (pre cut after:Grid) blank (columns:list nat) :
  applyGrid (CutRows (length pre) (length cut)) blank columns (pre++cut++after)=pre++after.
Proof. exact (axis_splice pre cut after []). Qed.
(* The selected interval is common across rows. The payload, the positions
   of object tokens, and all remaining columns can differ independently. *)
Inductive Band (i n:nat) (value:list A) : Grid -> Grid -> Prop :=
  | EmptyBand : Band i n value [] []
  | BandRow (pre cut after:list A) old next :
      length pre=i -> length cut=n -> Band i n value old next ->
      Band i n value ((pre++cut++after)::old) ((pre++value++after)::next).
Theorem columns_exact i n value old next :
  Band i n value old next ->
  map (fun row=>replaceAxis row i n value) old=next /\ length old=length next.
Proof.
  intro H. induction H as [|pre cut after old next P C H [E L]].
  - now split.
  - cbn [map length]. rewrite E,L. subst i n. now rewrite axis_splice.
Qed.
Theorem column_insert i old next blank (columns:list nat) :
  Band i 0 [blank] old next -> applyGrid (AddCol i) blank columns old=next.
Proof. intro H. exact (proj1 (columns_exact H)). Qed.
Theorem column_delete i n old next blank (columns:list nat) :
  Band i n [] old next -> applyGrid (CutCols i n) blank columns old=next.
Proof. intro H. exact (proj1 (columns_exact H)). Qed.

(* Construct the complete old/new pairing from coordinate bounds only.
   The proof does not take a selected band or an expected result as input. *)
Lemma cut_at {B:Type} (items:list B) i n :
  i+n<=length items ->
  exists pre cut tail, items=pre++cut++tail /\ length pre=i /\ length cut=n.
Proof.
  assert (split:forall (k:nat)(s:list B), k<=length s ->
       exists p r, s=p++r /\ length p=k).
  { induction k;intros s L.
    - exists [],s. now split.
    - destruct s as [|x s];[inversion L|].
      destruct (IHk s (le_S_n _ _ L)) as [l [r [E N]]].
      exists (x::l),r. now rewrite E;cbn [app length];rewrite N. }
  intro H. destruct (split i items (trans (plus_left i n) H)) as [pre [rest [E P]]].
  rewrite E,length_app,P in H.
  assert (N:n<=length rest).
  { clear -H. induction i;[exact H|apply IHi,le_S_n;exact H]. }
  destruct (split n rest N) as [cut [tail [F C]]].
  exists pre,cut,tail. now rewrite E,F.
Qed.
Fixpoint fits i n (g:Grid) :=
  match g with
  | []=>True
  | one::rest=>i+n<=length one /\ fits i n rest
  end.
Theorem any_columns i n value old :
  fits i n old ->
  Band i n value old (map (fun row=>replaceAxis row i n value) old).
Proof.
  induction old as [|row old IH];[intro;constructor|].
  intros [L R]. destruct (cut_at row i n L) as [p [k [s [E [P K]]]]].
  subst row i n. cbn [map]. rewrite axis_splice. constructor;auto.
Qed.
End Rectangle.
Print Assumptions toolbar_actions.
Print Assumptions selection_dispatch.
Print Assumptions columns_exact.
Print Assumptions row_delete.
Print Assumptions any_columns.
Print Assumptions toolbar_disabled.

(* The old row fast path was unsound even for an identical export:
   deleting the first of two equal runs exposes a different spelling. *)
Lemma same_from i xs :
  identicalFrom i xs=true -> xs=ownersFrom i (length xs).
Proof.
  revert i. induction xs as [|[x|] xs IH];intro i;[reflexivity| |discriminate].
  cbn [identicalFrom]. destruct (Nat.eqb x i) eqn:E;[|discriminate].
  apply eqb_true in E. subst x. intro H. cbn [length ownersFrom].
  now rewrite <- (IH (S i) H).
Qed.
Lemma original_matches i n :
  length (ownersFrom i n)=n /\ identicalFrom i (ownersFrom i n)=true.
Proof.
  revert i. induction n;intro i;[now split|].
  destruct (IHn (S i)) as [N H]. cbn [length ownersFrom identicalFrom].
  now rewrite N,H,self_equal.
Qed.
Theorem exact_reuse width axis same :
  reuseEntire width axis same=true <->
  axis=ownersFrom 0 width /\ same=true.
Proof.
  unfold reuseEntire. split.
  - destruct (Nat.eqb (length axis) width) eqn:L;[|discriminate].
    destruct (identicalFrom 0 axis) eqn:O;[|discriminate].
    apply eqb_true in L. split;[rewrite <-L;now apply same_from|assumption].
  - intros [-> ->]. destruct (original_matches 0 width) as [L I].
    now rewrite L,I,self_equal.
Qed.
Theorem fresh_column_no_alias width (pre post:list (option nat)) same :
  reuseEntire width (pre++None::post) same=false.
Proof.
  assert (never:forall i, identicalFrom i (pre++None::post)=false).
  { induction pre as [|[x|] xs IH];intro i;try reflexivity.
    cbn [app identicalFrom]. rewrite IH. now destruct (Nat.eqb _ _). }
  unfold reuseEntire. rewrite never. now destruct (Nat.eqb _ _).
Qed.
Theorem prior_owner_exact old same n :
  priorField old same=Some n <-> old=Some n /\ same=true.
Proof. destruct old,same;cbn;intuition discriminate. Qed.
Print Assumptions exact_reuse.
Print Assumptions fresh_column_no_alias.
Print Assumptions prior_owner_exact.
