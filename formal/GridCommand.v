(* Structural commands, not text deletion. The coordinate system starts
   at the header (row zero). Arbitrary cell types include E text, styled
   fields, nested code, formulas, and identical neighbouring cells. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations NativeEdit Rank Balance GridCommandProgram.
Set Implicit Arguments.

(* A caret clipped by a deletion stays in the same grid. An exhausted
   dimension was dispatched to ClearGrid, which has no cell cursor. *)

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

(* The selected interval is common across rows. The payload, the positions
   of object tokens, and all remaining columns can differ independently. *)
Inductive Band (i n:nat) (value:list A) : Grid -> Grid -> Prop :=
  | EmptyBand : Band i n value [] []
  | BandRow (pre cut after:list A) old next :
      length pre=i -> length cut=n -> Band i n value old next ->
      Band i n value ((pre++cut++after)::old) ((pre++value++after)::next).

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

End Rectangle.

(* The old row fast path was unsound even for an identical export:
   deleting the first of two equal runs exposes a different spelling. *)
