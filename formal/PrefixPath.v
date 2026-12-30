(* A node is observed by the ordered rows it owns. rows and length (rows l)
   below denote summary arguments. No production traversal computes them. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations IndexedRows Rank FenceLookup Balance Prefix PrefixProgram.
Set Implicit Arguments.

Fixpoint shape t :=
  match t with Empty=>Leaf | Branch l _ r _ => Node (shape l) 0 false (shape r) end.
Fixpoint sound t :=
  match t with
  | Empty=>True
  | Branch l x r m=>sound l /\ sound r /\ valid (rows l++x::rows r) m
  end.
Definition summary t :=
  match t with Empty=>exits (Some None) (fun _=>None) (fun _=>None)
             | Branch _ _ _ m => m end.
Lemma root t : sound t -> valid (rows t) (summary t).
Proof.
  destruct t as [|l x r m];[|intros [_ [_ H]];exact H].
  intro. split;[now intros z [=]|split;discriminate].
Qed.
Definition pull l x r :=
  Branch l x r (compose (rows l) (summary l) x (rows r) (summary r)).
Lemma pull_correct l x r : sound l -> sound r -> sound (pull l x r).
Proof. intros L R. split;[exact L|split;[exact R|]]. apply rebuild;now apply root. Qed.

(* A successful query counts one visit at each nonempty node it probes.
   A miss consults the left subtree, consumes exactly the pivot, then
   consults the right with the new state and an advanced source rank. *)
Theorem advance_ok t : sound t ->
  forall base c, fst (advance t base c)=walk (rows t) base c.
Proof.
  induction t as [|l L x r R m]; [reflexivity|].
  intros [A [B H]] i c. cbn [advance rows].
  destruct (lookup _ _ _ _) as [z|] eqn:K;[exact (@lookup_ok _ _ _ _ _ H K)|].
  cbn [fst]. rewrite concatenate,L,R;auto.
Qed.

Lemma partial l x r k :
  firstn (S k) (l++x::r) =
    if Nat.leb (S k) (length l) then firstn (S k) l
    else l++x::firstn (k-length l) (r:list Atom).
Proof.
  revert k. induction l as [|a l IH];intros [|k];try reflexivity.
  - cbn [length app Nat.leb Nat.sub]. change
      (a::firstn (S k) (l++x::r) =
       if Nat.leb (S k) (length l) then a::firstn (S k) l
       else a::(l++x::firstn (k-length l) r)).
    rewrite IH. now destruct (Nat.leb _ _).
Qed.
Theorem prefix_ok t : sound t ->
  forall n base c, fst (prefix t n base c)=walk (firstn n (rows t)) base c.
Proof.
  induction t as [|l L x r R m]; [intros _ [|n];reflexivity|].
  intros [A [B H]] [|k] base c;[reflexivity|].
  cbn [prefix rows]. rewrite partial. destruct (Nat.leb _ _);cbn [fst].
  - now apply L.
  - rewrite R,advance_ok,concatenate;auto.
Qed.
Print Assumptions prefix_ok.

(* A sufficient, checkable condition for the two first-hit slots to
   cover every incoming width. It permits arbitrarily wide fences. *)
Definition firstCovers xs := forall m, found m (maxima xs)=true ->
  exists b, firstBare (tilde m) xs=Some b /\ closes m b=true.
Definition ready t := forall i c, exists z, lookup (rows t) (summary t) i c=Some z.
Lemma emptyReady : ready Empty.
Proof.
  intros i [[m j]|];[|now exists None].
  now exists (Some (m,j)).
Qed.
Lemma prepared l x r : ready l -> ready r -> firstCovers (rows l++x::rows r) ->
  ready (pull l x r).
Proof.
  intros L R F.
  assert (G:forall c,exists z,combine (rows l) (summary l) x (rows r) (summary r) c=Some z).
  { intro c. destruct (L 0 c) as [z Z]. unfold combine. rewrite Z. apply R. }
  intros i c. unfold lookup. destruct (markerFree _) eqn:Q;[now exists c|].
  destruct c as [[m j]|].
  - cbn [known pull rows summary].
    destruct (found m _) eqn:H;[|now exists (Some (m,j))].
    destruct (F _ H) as [b [B C]]. unfold entry. rewrite B,C.
    cbn [compose leading]. rewrite B. destruct (G (Some (b,0))) as [out E].
    rewrite E. now exists (shift i out).
  - cbn [known pull rows summary compose idle]. destruct (G None) as [out E].
    rewrite E. now exists (shift i out).
Qed.
Fixpoint hot t :=
  match t with Empty=>True | Branch l _ r _=>hot l /\ hot r /\ ready t end.
Theorem hot_update l x r : hot l -> hot r ->
  firstCovers (rows l++x::rows r) -> hot (pull l x r).
Proof.
  intros L R H. split;[exact L|split;[exact R|]]. apply prepared;auto.
  - destruct l;[apply emptyReady|exact (proj2 (proj2 L))].
  - destruct r;[apply emptyReady|exact (proj2 (proj2 R))].
Qed.
Lemma charged t i c : hot t -> snd (advance t i c)<=1.
Proof.
  destruct t as [|l x r m];[intro;apply le_0_n|].
  intros [_ [_ H]]. destruct (H i c) as [z Z]. cbn [advance].
  cbn [summary] in Z. rewrite Z. constructor.
Qed.
Theorem query_bound t : hot t -> forall n base c,
    snd (prefix t n base c)<=two (levels (shape t)).
Proof.
  induction t as [|l L x r R m];[intros;apply le_0_n|].
  intros [A [B H]] [|k] base c;[apply le_0_n|].
  cbn [prefix shape levels]. rewrite two_step. destruct (Nat.leb _ _);cbn [snd].
  - apply le_n_S,le_S. eapply trans;[apply L;exact A|apply two_increases,max_l].
  - apply le_n_S. change (S (two (Nat.max (levels (shape l)) (levels (shape r))))) with (1+two (Nat.max (levels (shape l)) (levels (shape r)))).
    apply plus_both;[now apply charged|].
    eapply trans;[apply R;exact B|apply two_increases,max_r].
Qed.
Theorem prefix_logarithmic t : balanced (shape t) -> hot t ->
  floorBound (levels (shape t)) <= leaves (shape t) /\
  forall n base c, snd (prefix t n base c)<=two (levels (shape t)).
Proof. intros B H. split;[exact (height_bound (full_height _ B))|now apply query_bound]. Qed.
Print Assumptions hot_update.
Print Assumptions prefix_logarithmic.

(* On a point edit propagate one bit. Retention is allowed only for
   equal lexical keys. Rotations and range joins always call pull. *)
Definition install changed l x r m :=
  if changed:bool then pull l x r else Branch l x r m.
Lemma install_rows changed l x r m :
  rows (install changed l x r m)=rows l++x::rows r.
Proof. now destruct changed. Qed.
Lemma maintain l x r old m changed :
  sound l -> sound r -> valid old m ->
  (changed=false -> sameKeys old (rows l++x::rows r)) ->
  sound (install changed l x r m) /\
  (changed=false -> sameKeys old (rows (install changed l x r m))).
Proof.
  intros L R V K. rewrite install_rows. split;[|exact K].
  destruct changed;[now apply pull_correct|].
  split;[exact L|split;[exact R|]]. exact (@retain _ _ _ (K eq_refl) V).
Qed.
Definition equalKey (a b:Atom) : {delimiter a=delimiter b}+{delimiter a<>delimiter b}.
Proof. repeat decide equality. Defined.
Fixpoint replaceAt t n a : Index*bool :=
  match t with
  | Empty=>(Empty,false)
  | Branch l x r m=>
    let mid:=length (rows l) in
    if Nat.eqb n mid then
      let changed:=if equalKey x a then false else true in
      (install changed l a r m,changed)
    else if Nat.ltb n mid then
      let p:=replaceAt l n a in
      (install (snd p) (fst p) x r m,snd p)
    else
      let p:=replaceAt r (n-mid-1) a in
      (install (snd p) l x (fst p) m,snd p)
  end.
Lemma share_left l l' x r : sameKeys l l' -> sameKeys (l++x::r) (l'++x::r).
Proof.
  unfold sameKeys. revert l'. induction l as [|a l IH];intros [|b rest] H;
    try discriminate;[reflexivity|]. injection H as E R.
  cbn [app map]. now rewrite E,(IH _ R).
Qed.
Lemma share_right l x r r' : sameKeys r r' -> sameKeys (l++x::r) (l++x::r').
Proof.
  unfold sameKeys. intro H. induction l;cbn [app map];now rewrite ?H,?IHl.
Qed.
Theorem point_ok t : sound t -> forall n a,
  sound (fst (replaceAt t n a)) /\
  (snd (replaceAt t n a)=false -> sameKeys (rows t) (rows (fst (replaceAt t n a)))).
Proof.
  induction t as [|l L x r R m]; [intros;split;[exact I|reflexivity]|].
  intros [A [B V]] n a. cbn [replaceAt].
  destruct (Nat.eqb _ _).
  - apply maintain;auto. destruct (equalKey x a);[intro;now apply replaceKey|discriminate].
  - destruct (Nat.ltb _ _).
    + destruct (L A n a) as [T K]. apply maintain;auto. intro H. now apply share_left,K.
    + destruct (R B (n-length (rows l)-1) a) as [T K]. apply maintain;auto.
      intro H. now apply share_right,K.
Qed.
Print Assumptions point_ok.
