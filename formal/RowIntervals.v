(* Derive the row interval from arbitrary source strings. Empty physical
   rows, multiple separators and the virtual last row are all observable. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations Rendering StringEditor NativeEdit
  Rank FenceLookup RankProgram NativeRank TreeProgram Balance Bridge Partitions BuildTree RankSplice.
Set Implicit Arguments.

Definition front (u:nat) (xs:list Text) :=
  if Nat.eqb u LF then []::xs else
    match xs with []=>[] | x::rest=>(u::x)::rest end.
Lemma physical_cons u s : physical (u::s)=front u (physical s).
Proof.
  unfold physical,split. cbn [fold_right]. unfold prepend,front.
  now destruct (Nat.eqb u LF).
Qed.
Lemma nonempty s : physical s<>[].
Proof. discriminate. Qed.
Lemma front_suffix x xs tail : xs<>[] ->
  front x (xs++tail)=front x xs++tail.
Proof. intros H. destruct xs;[contradiction|]. unfold front. now destruct (Nat.eqb x LF). Qed.

(* Split the start at the last separator, retaining its entire following
   prefix as an edge. No search for a word, delimiter or equal neighbour. *)
Fixpoint startAt (s:Text) : list Text*Text :=
  match s with
  | [] => ([],[])
  | x::xs =>
    let '(earlier,last):=startAt xs in
    if Nat.eqb x LF then ([]::earlier,last)
    else match earlier with
      | [] => ([],x::last)
      | a::tail => ((x::a)::tail,last)
    end
  end.
Theorem prefix_cut s rest :
  physical (s++rest)=fst (startAt s) ++ physical (snd (startAt s)++rest).
Proof.
  induction s as [|x s IH]; [reflexivity|].
  cbn [app startAt]. rewrite physical_cons,IH.
  destruct (startAt s) as [e last]. cbn [fst snd].
  destruct (Nat.eqb x LF) eqn:E.
  - unfold front. now rewrite E.
  - destruct e as [|a tail]; cbn [fst snd app].
    + rewrite physical_cons. reflexivity.
    + unfold front. now rewrite E.
Qed.
Lemma first_row s :
  physical (headRow (split s))=[headRow (split s)].
Proof.
  induction s as [|x s IH]; [reflexivity|].
  change (physical (headRow (prepend x (split s)))=[headRow (prepend x (split s))]).
  unfold prepend. destruct (Nat.eqb x LF) eqn:E;[reflexivity|].
  cbn [headRow]. rewrite physical_cons, IH. unfold front. now rewrite E.
Qed.
Theorem suffix_cut a suffix :
  physical (a++suffix)=physical (a++headRow (split suffix))++tailRows (split suffix).
Proof.
  induction a as [|x a IH].
  - cbn [app]. now rewrite first_row.
  - cbn [app]. rewrite !physical_cons, IH, front_suffix;[reflexivity|apply nonempty].
Qed.
Definition affected old before after :=
  physical (snd (startAt before) ++ old ++ headRow (split after)).
Theorem exactly_local l old r :
  physical (l++old++r)=fst (startAt l)++affected old l r++tailRows (split r).
Proof.
  rewrite prefix_cut,app_assoc, (suffix_cut (snd (startAt l)++old) r),<-app_assoc.
  reflexivity.
Qed.

Fixpoint flagAt (xs:list bool) i :=
  match xs,i with [],_=>false | x::_,0=>x | _::tail,S n=>flagAt tail n end.

Definition flags t := map snd (order t).
Definition buildList (xs:list bool) :=
  generate (flagAt xs) (length xs) 0 (length xs).

Lemma map_length {A B:Type} (f:A->B) xs : length (map f xs)=length xs.
Proof. induction xs;cbn [map length];now try rewrite IHxs. Qed.
Lemma map_join {A B:Type} (f:A->B) xs ys : map f (xs++ys)=map f xs++map f ys.
Proof. induction xs;cbn [map app];now try rewrite IHxs. Qed.

Lemma keep_rows {A:Type} (l r:list A) :
  firstn (length l) (l++r)=l /\ skipn (length l) (l++r)=r.
Proof.
  induction l as [|x xs [L R]]; [now split|]. cbn [length app firstn skipn]. now rewrite L,R.
Qed.
Definition indexes (predicate:Text->bool) s t :=
  balanced t /\ flags t=map predicate (physical s).

(* A written row may change a distant mate. The index is still updated
   from just the actual source cut. Querying its maxima sees the same
   candidates as lexing the new string from its first character. *)
