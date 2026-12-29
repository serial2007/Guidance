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
Theorem physical_length s : length (physical s)<=S (length s).
Proof.
  induction s as [|x s IH]; [constructor|].
  rewrite physical_cons. cbn [length]. unfold front.
  destruct (Nat.eqb x LF);[now apply le_n_S|].
  destruct (physical s);cbn [length] in *;auto using le_S,le_0_n.
Qed.
Print Assumptions exactly_local.

Fixpoint flagAt (xs:list bool) i :=
  match xs,i with [],_=>false | x::_,0=>x | _::tail,S n=>flagAt tail n end.
Lemma at_start xs : forall base f,
  (forall i, f (base+i)=flagAt xs i) ->
  map snd (stream f base (length xs))=xs.
Proof.
  induction xs as [|x xs IH];intros base f H; [reflexivity|].
  cbn [stream length map].
  pose proof (H 0) as A. rewrite <-plus_n_O in A. rewrite A. f_equal.
  apply IH. intro i. cbn [Nat.add]. rewrite (plus_n_Sm base i). exact (H (S i)).
Qed.
Definition flags t := map snd (order t).
Definition buildList (xs:list bool) :=
  generate (flagAt xs) (length xs) 0 (length xs).
Theorem from_list xs :
  exists t, buildList xs=Some t /\ balanced t /\ flags t=xs /\ nodes t=length xs.
Proof.
  destruct (@generated (flagAt xs) (length xs) 0 (length xs) (le_n _))
    as [t [G [B [N [_ O]]]]].
  exists t. split;[assumption|]. split;[assumption|]. split;[|assumption].
  unfold flags. rewrite O. apply at_start. reflexivity.
Qed.
Lemma flag_count t : length (flags t)=nodes t.
Proof.
  rewrite <-order_size. unfold flags. induction (order t) as [|x xs IH];
    cbn [length map]; now try rewrite IH.
Qed.
Lemma map_length {A B:Type} (f:A->B) xs : length (map f xs)=length xs.
Proof. induction xs;cbn [map length];now try rewrite IHxs. Qed.
Lemma map_join {A B:Type} (f:A->B) xs ys : map f (xs++ys)=map f xs++map f ys.
Proof. induction xs;cbn [map app];now try rewrite IHxs. Qed.
Lemma map_start {A B:Type} (f:A->B) xs i :
  map f (firstn i xs)=firstn i (map f xs).
Proof. revert xs. induction i;intros [|a xs];cbn [map firstn];now try rewrite IHi. Qed.
Lemma map_end {A B:Type} (f:A->B) xs i :
  map f (skipn i xs)=skipn i (map f xs).
Proof. revert xs. induction i;intros [|a xs];cbn [map skipn];auto. Qed.
Lemma keep_rows {A:Type} (l r:list A) :
  firstn (length l) (l++r)=l /\ skipn (length l) (l++r)=r.
Proof.
  induction l as [|x xs [L R]]; [now split|]. cbn [length app firstn skipn]. now rewrite L,R.
Qed.
Definition indexes (predicate:Text->bool) s t :=
  balanced t /\ flags t=map predicate (physical s).
Theorem initial_index predicate s :
  exists t, buildList (map predicate (physical s))=Some t /\ indexes predicate s t.
Proof.
  destruct (from_list (map predicate (physical s))) as [t [H [A [B _]]]].
  exists t. unfold indexes. auto.
Qed.
Lemma ranks_agree predicate s t :
  indexes predicate s t -> nodes t=length (physical s).
Proof. intros [_ E]. now rewrite <-flag_count,E,map_length. Qed.
Theorem works_on_text predicate s t i b low :
  indexes predicate s t ->
  exists h, floorBound h<=S (S (length s)) /\ pulls t i<=h /\
    visits (nativeModify t i b) 0 low<=four h /\
    nativeSearch (nativeModify t i b) 0 low=linear (nativeModify t i b) 0 low.
Proof.
  intro I. apply exact_work;[exact (proj1 I)|].
  rewrite (ranks_agree I). apply physical_length.
Qed.
Print Assumptions works_on_text.

(* A written row may change a distant mate. The index is still updated
   from just the actual source cut. Querying its maxima sees the same
   candidates as lexing the new string from its first character. *)
Theorem list_update t (pre old insert suffix:list bool) limit :
  balanced t -> flags t=pre++old++suffix ->
  length (pre++old++suffix)<=limit -> length (pre++insert++suffix)<=limit ->
  exists incoming next dropped work,
    buildList insert=Some incoming /\
    nativeSplice limit t (Some (length pre)) (Some (length old)) incoming=
      Some (next,dropped,work) /\
    balanced next /\ flags next=pre++insert++suffix /\ flags dropped=old /\
    work<=spliceCost (levels t) (levels incoming).
Proof.
  intros B O U V. destruct (from_list insert) as [i [I [J [K N]]]].
  assert (T:nodes t=length pre+length old+length suffix).
  { rewrite <-flag_count,O,!length_app,assoc. reflexivity. }
  rewrite !length_app,assoc in U. rewrite !length_app,assoc in V.
  assert (A:length pre<=nodes t).
  { rewrite T,<-assoc. apply plus_left. }
  assert (R:length old<=nodes t-length pre).
  { rewrite T,<-assoc,sub_plus. apply plus_left. }
  destruct (@splice_correct t _ _ i B J A R) as [x [y [w [P [X [_ [W [H C]]]]]]]].
  exists i,x,y,w. split;[exact I|]. split.
  - unfold nativeSplice. rewrite N,T.
    replace (length pre+length insert+length suffix) with
      (length pre+length suffix+length insert) in V by
      (rewrite <- !assoc,(comm (length insert) (length suffix));reflexivity).
    rewrite (size_legal _ _ _ _ _ (proj1 (le_bool _ _) U) (proj1 (le_bool _ _) V)). exact P.
  - split;[exact X|].
    unfold flags in *. rewrite W,H,!map_join,!map_start,!map_end,O,K.
    destruct (keep_rows pre (old++suffix)) as [L D].
    destruct (keep_rows old suffix) as [Q S]. now rewrite L,D,Q,S.
Qed.
