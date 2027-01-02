(* Lexical prefix queries in SemanticLines. Oracle: walk the raw rows with
   no tree, no cached exits and no assumption that the input is balanced. *)
From Corelib Require Import Lists.ListDef.
Require Import Kernel Operations EditRender IndexedRows StringEditor Rank.
Set Implicit Arguments.

Definition sameKeys (xs ys:list Atom) := map delimiter xs=map delimiter ys.

(* C++ stores just the signed width in Path, not the bare bit: that bit
   matters to a candidate closer, never to an incoming opener. *)
Definition key m := mark (tilde m) (extra m) false.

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

Definition known xs t start (c:Cursor) : Answer :=
  match c with
  | Some (m,_) =>
    if found m (maxima xs) then option_map (shift start) (entry xs t m)
    else Some c
  | None => option_map (shift start) (idle t)
  end.

(* Fast return for marker-free summaries in lookup. No cursor state
   changes, even when the subtree lies inside an unclosed fence. *)
Fixpoint markerFree xs :=
  match xs with []=>true | x::tail=>
    match delimiter x with None=>markerFree tail | _=>false end end.

Inductive Index :=
| Empty
| Branch (l:Index) (x:Atom) (r:Index) (memo:Table).
Fixpoint rows t :=
  match t with Empty=>[] | Branch l x r _ => rows l++x::rows r end.
Definition lookup xs t i c :=
  if markerFree xs then Some c else known xs t i c.

(* One bounded pull: try both children once, with their actual relative
   positions. A miss stays unknown. No descent on a cold child. *)
Definition combine l lt x r rt c :=
  match lookup l lt 0 c with
  | None => None
  | Some before => lookup r rt (S (length l)) (consume before (length l) x)
  end.

Definition compose l lt x r rt :=
  let tryPath := combine l lt x r rt in
  exits (tryPath None)
    (fun k => match firstBare k (l++x::r) with
              | None => None
              | Some b => tryPath (Some (b,0))
              end)
    (fun _=>None).

Definition unshift origin (out:Cursor) : Cursor :=
  match out with None=>None | Some (m,r)=>Some (m,r-origin) end.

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

(* Reduction in Lines::operator+. Test both incoming kinds and every
   width, even widths which do not occur as openings in the source. *)
