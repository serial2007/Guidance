(* A retained row is a concrete occurrence outside the changed rank
   interval. Content equality with a neighbour is never a retention test. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit NativeRank RowIntervals Edges.
Set Implicit Arguments.
Definition empty (t:Text) := match t with []=>true | _=>false end.
Definition starts (t:Text) := match t with []=>false | x::_=>Nat.eqb x LF end.
Fixpoint ends (t:Text) :=
  match t with []=>false | x::xs=>if empty xs then Nat.eqb x LF else ends xs end.
Fixpoint plain (t:Text) :=
  match t with []=>true | x::xs=>if Nat.eqb x LF then false else plain xs end.

Lemma just_one s : plain s=true -> physical s=[s].
Proof.
  induction s as [|x s IH];[reflexivity|]. cbn [plain].
  destruct (Nat.eqb x LF) eqn:E;[discriminate|].
  intro H. rewrite physical_cons,(IH H). unfold front. now rewrite E.
Qed.
Lemma line_break s tail : plain s=true ->
  physical (s++LF::tail) = s::physical tail.
Proof.
  induction s as [|x s IH].
  - cbn [app]. rewrite physical_cons. reflexivity.
  - cbn [plain app]. destruct (Nat.eqb x LF) eqn:E; [discriminate|].
    intro H. rewrite physical_cons,(IH H). unfold front. now rewrite E.
Qed.
Lemma last_break s t : plain t=true ->
  physical (s++LF::t) = physical s ++ [t].
Proof.
  intro H. rewrite suffix_cut. unfold split at 1 2.
  change (physical (s++[]) ++ (headRow (split t)::tailRows (split t)) = physical s ++ [t]).
  assert (B:s++[]=s) by (clear;induction s;cbn [app];auto;now f_equal).
  rewrite B. exact (f_equal (fun x=>physical s++x) (just_one t H)).
Qed.

Definition begins v r := orb (starts v) (andb (empty v) (empty r)).
Definition finishes l v := orb (ends v) (andb (empty v) (empty l)).
Definition allowedEdges l v r (a z:bool) :=
  (a=true -> begins v r=true) /\ (z=true -> finishes l v=true) /\
  (a=true -> z=true -> empty v=false).
Definition edges l d r v :=
  retainedEdges (negb (empty l)) (negb (finishes l d)) (begins d r)
                (empty r) (negb (plain d)) (empty v) (starts v) (ends v).

Definition kept (a:bool) (x:Text) := if a then [x] else [].

(* The fast path modifies one preclassified row without changing tree
   shape. Its result has the same flags as the full cut-and-join path. *)
Require Import Rendering Rank FenceLookup RankProgram Balance Bridge Partitions BuildTree RankSplice.
Fixpoint writeItem {A:Type} (xs:list A) i (b:A) :=
  match xs,i with
  | [],_ => []
  | _::rest,0=>b::rest
  | h::rest,S j=>h::writeItem rest j b
  end.

Require Import Restriction TreeProgram.
Definition changeRows limit t start removed (fresh:list bool) :=
  match removed,fresh with
  | 1,b::[] => Some (nativeModify t start b)
  | _,_ =>
    match buildList fresh with
    | None=>None
    | Some incoming =>
      match nativeSplice limit t (Some start) (Some removed) incoming with
      | Some (out,_,_)=>Some out
      | None=>None
      end
    end
  end.

(* The flags translate typed endpoint facts. keepFirst and keepLast
   determine both which existing rows remain and which inserted LFs are
   excluded from the input to buildRange. *)
Definition applyRows {A T:Type} (applyChange:nat->T->nat->nat->list A->option T)
    (pred:Text->A) limit t l old v r :=
  let a:=snd (startAt l) in let b:=headRow (split r) in
  let '(first,last):=edges a old b v in
  applyChange limit t (length (fst (startAt l))+asCount first)
    (length (affected old l r)-asCount first-asCount last)
    (map pred (assembledRows a v b first last)).
Definition retainedIndex := applyRows changeRows.

(* Lengths and marker eligibility are observations of the same edit.
   Parameterize the proof over the stored value, keeping one definition
   of the physical cuts and the insertion program. *)
