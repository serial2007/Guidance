(* Lexical prefix queries in SemanticLines. Oracle: walk the raw rows with
   no tree, no cached exits and no assumption that the input is balanced. *)
From Corelib Require Import Lists.ListDef.
Require Import Kernel Operations EditRender IndexedRows StringEditor Rank.
Set Implicit Arguments.

Lemma concatenate xs ys : forall i c,
  walk (xs++ys) i c = walk ys (i+length xs) (walk xs i c).
Proof.
  induction xs as [|x xs IH];intros i c.
  - now rewrite <-plus_n_O.
  - cbn [walk app length]. rewrite IH,<-plus_n_Sm. reflexivity.
Qed.

Definition sameKeys (xs ys:list Atom) := map delimiter xs=map delimiter ys.
Lemma changePayload xs ys : sameKeys xs ys ->
  forall i c, walk xs i c=walk ys i c.
Proof.
  unfold sameKeys. revert ys. induction xs as [|x xs IH];intros [|y ys] H i c;
    try discriminate;[reflexivity|].
  injection H as K R. cbn [walk]. unfold consume. rewrite K. now apply IH.
Qed.
Lemma replaceKey l x y r : delimiter x=delimiter y ->
  sameKeys (l++x::r) (l++y::r).
Proof. intro D. induction l as [|a l IH];unfold sameKeys in *;cbn [app map].
  - now rewrite D.
  - now rewrite IH.
Qed.

(* C++ stores just the signed width in Path, not the bare bit: that bit
   matters to a candidate closer, never to an incoming opener. *)
Definition key m := mark (tilde m) (extra m) false.
Lemma sameEntry xs a b : key a=key b -> found a (maxima xs)=true ->
  forall i r q, walk xs i (Some (a,r))=walk xs i (Some (b,q)).
Proof.
  intro E. induction xs as [|x xs IH];intros M i r q.
  - unfold found,lane in M. destruct (tilde a); discriminate.
  - cbn [maxima] in M. rewrite add_correct in M.
    cbn [walk]. unfold consume at 1 2. destruct (delimiter x) as [d|];[|now apply IH].
    assert (H:closes a d=closes b d).
    { unfold key in E. injection E as K W. unfold closes. now rewrite K,W. }
    rewrite <-H. destruct (closes a d);[reflexivity|now apply IH].
Qed.
(* Caching is partial. None denotes a miss, Some None is a proven idle
   exit. A single fixed-width record represents each kind of first hit.
   A later hit can occupy an exact-width slot only. *)
Definition Answer := option Cursor.
Definition accurate (xs:list Atom) c (q:Answer) :=
  forall result, q=Some result -> result=walk xs 0 c.
Record Table := exits {
  idle:Answer;
  leading:bool->Answer;
  later:bool->option (Marker*Cursor)
}.
Definition valid xs t :=
  accurate xs None (idle t) /\
  (forall k b, firstBare k xs=Some b -> accurate xs (Some (b,0)) (leading t k)) /\
  (forall k m out, later t k=Some (m,out) -> out=walk xs 0 (Some (m,0))).

Lemma first_candidate xs k b : firstBare k xs=Some b ->
  tilde b=k /\ closes b b=true.
Proof.
  induction xs as [|x xs IH];[discriminate|].
  cbn [firstBare]. destruct (delimiter x) as [[tag n can]|];[|exact IH].
  assert (U:Nat.leb n n=true) by (clear;induction n;auto). cbn [bare tilde]. destruct can,k,tag;cbn [andb negb];try exact IH;
    intro E;injection E as E;subst b;unfold closes;cbn [bare tilde extra negb andb];
    now rewrite U.
Qed.

Lemma sameFirst xs ys : sameKeys xs ys ->
  forall k, firstBare k xs=firstBare k ys.
Proof.
  unfold sameKeys. revert ys. induction xs as [|x xs IH];intros [|y ys] H k;
    try discriminate;[reflexivity|].
  injection H as K R. cbn [firstBare]. now rewrite K,(IH ys R).
Qed.
Theorem retain xs ys t : sameKeys xs ys -> valid xs t -> valid ys t.
Proof.
  intros Q [I [L M]]. unfold valid,accurate in *.
  split;[intros;rewrite <-(@changePayload _ _ Q);auto|split].
  - intros k b B out E. rewrite <-(@sameFirst _ _ Q) in B.
    rewrite <-(@changePayload _ _ Q). eauto.
  - intros k m out E. rewrite <-(@changePayload _ _ Q). eauto.
Qed.

Definition sameMarker (a b:Marker) : {key a=key b}+{key a<>key b}.
Proof. repeat decide equality. Defined.
Definition laterResult t m :=
  match later t (tilde m) with
  | Some (q,out) => if sameMarker m q then Some out else None
  | None => None
  end.
Definition entry xs t m :=
  match firstBare (tilde m) xs with
  | Some b => if closes m b then leading t (tilde m) else laterResult t m
  | None => laterResult t m
  end.
Lemma readEntry xs t m : valid xs t -> found m (maxima xs)=true ->
  accurate xs (Some (m,0)) (entry xs t m).
Proof.
  intros [_ [L M]] F out. unfold entry,laterResult.
  assert (R:laterResult t m=Some out -> out=walk xs 0 (Some (m,0))).
  { unfold laterResult. destruct (later t (tilde m)) as [[q c]|] eqn:E;[|discriminate].
    destruct (sameMarker m q) as [K|];[|discriminate].
    intro O. injection O as O. subst c.
    rewrite (@sameEntry xs m q K F 0 0 0). eauto. }
  destruct (firstBare (tilde m) xs) as [b|] eqn:B; [|exact R].
  destruct (closes m b) eqn:C;[|exact R].
  destruct (@first_candidate xs _ _ B) as [K H].
  rewrite (@first_exit xs m b b 0 0 (eq_sym K) B C H 0). apply L. exact B.
Qed.

Definition known xs t start (c:Cursor) : Answer :=
  match c with
  | Some (m,_) =>
    if found m (maxima xs) then option_map (shift start) (entry xs t m)
    else Some c
  | None => option_map (shift start) (idle t)
  end.
Theorem exact_exit xs t i c out :
  valid xs t -> known xs t i c=Some out -> out=walk xs i c.
Proof.
  intro V. destruct c as [[m r]|];cbn [known].
  - rewrite relative_exit. destruct (found _ _) eqn:H;[|now intros [=]].
    pose proof (@readEntry xs t m V H) as P.
    destruct (entry xs t m) as [z|];[|discriminate].
    intro E. injection E as E. rewrite <-E. now rewrite (P z eq_refl).
  - rewrite empty_entry. destruct V as [P _]. unfold accurate in P.
    destruct (idle t) as [z|];[|discriminate].
    intro E. injection E as E. rewrite <-E. now rewrite (P z eq_refl).
Qed.

(* Fast return for marker-free summaries in lookup. No cursor state
   changes, even when the subtree lies inside an unclosed fence. *)
Fixpoint markerFree xs :=
  match xs with []=>true | x::tail=>
    match delimiter x with None=>markerFree tail | _=>false end end.
Lemma transparent xs : markerFree xs=true -> forall i c, walk xs i c=c.
Proof.
  induction xs as [|x xs IH];[reflexivity|].
  cbn [markerFree walk]. unfold consume at 1. destruct (delimiter x);[discriminate|].
  intros H i c. rewrite IH;[now destruct c as [[a b]|]|exact H].
Qed.

Inductive Index :=
| Empty
| Branch (l:Index) (x:Atom) (r:Index) (memo:Table).
Fixpoint rows t :=
  match t with Empty=>[] | Branch l x r _ => rows l++x::rows r end.
Definition lookup xs t i c :=
  if markerFree xs then Some c else known xs t i c.
Theorem lookup_ok xs t i c out : valid xs t ->
  lookup xs t i c=Some out -> out=walk xs i c.
Proof.
  intro V. unfold lookup. destruct (markerFree xs) eqn:H;[|now apply exact_exit].
  rewrite (transparent xs H). now intros [=].
Qed.

(* One bounded pull: try both children once, with their actual relative
   positions. A miss stays unknown. No descent on a cold child. *)
Definition combine l lt x r rt c :=
  match lookup l lt 0 c with
  | None => None
  | Some before => lookup r rt (S (length l)) (consume before (length l) x)
  end.
Theorem combine_ok l lt x r rt c :
  valid l lt -> valid r rt ->
  accurate (l++x::r) c (combine l lt x r rt c).
Proof.
  intros L R out. unfold combine. destruct (lookup l lt 0 c) as [a|] eqn:E;[|discriminate].
  rewrite concatenate,(@lookup_ok _ _ _ _ _ L E). cbn [walk Nat.add].
  now apply lookup_ok.
Qed.
Definition compose l lt x r rt :=
  let tryPath := combine l lt x r rt in
  exits (tryPath None)
    (fun k => match firstBare k (l++x::r) with
              | None => None
              | Some b => tryPath (Some (b,0))
              end)
    (fun _=>None).
Theorem rebuild l lt x r rt :
  valid l lt -> valid r rt -> valid (l++x::r) (compose l lt x r rt).
Proof.
  intros L R. unfold valid. cbn [compose idle leading later].
  split;[now apply combine_ok|split].
  - intros k b B. rewrite B. now apply combine_ok.
  - discriminate.
Qed.
Print Assumptions retain.
Print Assumptions rebuild.
Print Assumptions exact_exit.

Definition unshift origin (out:Cursor) : Cursor :=
  match out with None=>None | Some (m,r)=>Some (m,r-origin) end.
Lemma undo_shift i out : unshift i (shift i out)=out.
Proof.
  destruct out as [[m r]|];[|reflexivity].
  unfold unshift,shift. now rewrite sub_plus.
Qed.
Definition setLane {A:Type} (k:bool) (value:A) (old:bool->A) :=
  fun i:bool=> if (if i then k else negb k) then value else old i.
Definition learn xs t (c:Cursor) out :=
  match c with
  | None => exits (Some out) (leading t) (later t)
  | Some (m,_) =>
    let k:=tilde m in
    let storeExact:=exits (idle t) (leading t) (setLane k (Some (m,out)) (later t)) in
    match firstBare k xs with
    | Some b => if closes m b
                then exits (idle t) (setLane k (Some out) (leading t)) (later t)
                else storeExact
    | None => storeExact
    end
  end.
Lemma replaceLane {A} k (v:A) old j :
  (j=k /\ setLane k v old j=v) \/ setLane k v old j=old j.
Proof. destruct k,j;unfold setLane;auto. Qed.
Lemma learned xs t c i : valid xs t -> known xs t i c=None ->
  valid xs (learn xs t c (unshift i (walk xs i c))).
Proof.
  intros [I [L M]]. destruct c as [[m n]|];cbn [known learn].
  - rewrite relative_exit. destruct (found _ _) eqn:H;[|discriminate].
    rewrite undo_shift. intro U.
    assert (T:valid xs (exits (idle t) (leading t)
      (setLane (tilde m) (Some (m,walk xs 0 (Some (m,0)))) (later t)))).
    { split;[exact I|split;[exact L|]]. cbn [later]. intros j b result.
      destruct (replaceLane (tilde m) (Some (m,walk xs 0 (Some (m,0)))) (later t) j)
        as [[_ E]|E];rewrite E;[now intros [= -> ->]|eauto]. }
    destruct (firstBare (tilde m) xs) as [b|] eqn:B;[|exact T].
    destruct (closes m b) eqn:F;[|exact T].
    split;[exact I|split;[|exact M]]. cbn [leading]. intros j q Q.
    destruct (replaceLane (tilde m) (Some (walk xs 0 (Some (m,0)))) (leading t) j)
      as [[J E]|E];rewrite E;[|eauto]. subst j.
    rewrite B in Q. injection Q as Q. subst q. unfold accurate. intros res [= <-].
    destruct (@first_candidate xs _ _ B) as [K C].
    exact (@first_exit xs m b b 0 0 (eq_sym K) B F C 0).
  - rewrite empty_entry,undo_shift. intro. split;[|auto]. unfold accurate. now intros res [=].
Qed.
Print Assumptions learned.

(* Reduction in Lines::operator+. Test both incoming kinds and every
   width, even widths which do not occur as openings in the source. *)
Theorem combined a b k m :
  markerFree (a++b)=andb (markerFree a) (markerFree b) /\
  firstBare k (a++b)=
    (match firstBare k a with Some x=>Some x | None=>firstBare k b end) /\
  found m (maxima (a++b))=orb (found m (maxima a)) (found m (maxima b)).
Proof.
  induction a as [|x a [U [V W]]].
  - split;[reflexivity|split;[reflexivity|]].
    assert (P:found m (maxima [])=false) by (unfold found,lane; now destruct (tilde m)).
    now rewrite P.
  - cbn [app markerFree firstBare maxima]. rewrite U,V,!add_correct,W.
    destruct (delimiter x) as [d|];[|now repeat split].
    destruct (andb (bare d) _), (closes m d);now repeat split.
Qed.
Print Assumptions combined.
