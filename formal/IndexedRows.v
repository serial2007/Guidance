(* The specification scans the tail of the string to decide each opening.
   The live path uses cached lexical atoms and per-kind maximum closers.
   Reusing an atom does not authorize reusing its old semantic role. *)
From Corelib Require Import Lists.ListDef.
Require Import Kernel EditRender Operations Rendering Rank.
Set Implicit Arguments.

Definition Widths := (nat*nat)%type.
Definition lane (kind:bool) (w:Widths) := if kind then snd w else fst w.
(* Zero means absent. Marker.extra counts units after the required three. *)
Definition level m := S (S (S (extra m))).
Definition add (m:option Marker) (w:Widths) :=
  match m with
  | Some t =>
    if bare t then
      if tilde t then (fst w,longestCloser (level t) (snd w))
      else (longestCloser (level t) (fst w),snd w)
    else w
  | None => w
  end.
Definition found m w := closerHere (lane (tilde m) w) (level m).

Record Atom := atom { raw:Text; delimiter:option Marker; damaged:bool }.
Definition tokenize broken s := atom s (boundary s) (broken s).
Definition sameText (a b:Text) : {a=b}+{a<>b}.
Proof. repeat decide equality. Defined.
Fixpoint relex broken xs (cache:list Atom) :=
  match xs with
  | [] => []
  | x::rest =>
    match cache with
    | [] => map (tokenize broken) xs
    | a::tail =>
      (if sameText x (raw a) then a else tokenize broken x) :: relex broken rest tail
    end
  end.

(* A logical suffix summary is independent of the physical tree shape.
   Every closer represented inside a code payload is also retained. *)
Fixpoint maxima (xs:list Atom) :=
  match xs with [] => (0,0) | a::tail => add (delimiter a) (maxima tail) end.

Definition classify state a suffix :=
  match state with
  | None =>
    match delimiter a with
    | None => (if damaged a then ErrorRow else Body,None)
    | Some m => if found m (maxima suffix) then (Opening,Some m) else (ErrorRow,None)
    end
  | Some m =>
    match delimiter a with
    | None => (Code,Some m)
    | Some b =>
      if Kernel.closes (bare b) (if tilde m then tilde b else negb (tilde b))
                        (level m) (level b) then (Closing,None) else (Code,Some m)
    end
  end.

Fixpoint project state atoms :=
  match atoms with
  | [] => []
  | a::tail =>
    let '(kind,next) := classify state a tail in
    row (raw a) kind :: project next tail
  end.

Definition liveKeys c atoms :=
  let rows := if sourceMode c then map (fun a => row (raw a) Body) atoms
              else project None atoms in
  layout c rows 0 1.

(* The decision to skip a complete subtree uses precisely two words.
   A marker of the other kind never satisfies the comparison. *)
Definition merge (a b:Widths) :=
  (longestCloser (fst a) (fst b),longestCloser (snd a) (snd b)).

Definition singleton a := add (delimiter a) (0,0).

(* The raw pane tracks an active fence even while its closer is still
   being typed. The rich pane above uses lookahead and marks it E.
   Cache only the exit of a run in which the entering opener was
   consumed. An opener that survives must keep the caller's own rank. *)
Definition Cursor := option (Marker*nat).
Definition consume (c:Cursor) i x : Cursor :=
  match c,delimiter x with
  | None,Some m => Some (m,i)
  | Some (m,_),Some t => if EditRender.closes m t then None else c
  | _,None => c
  end.
Fixpoint walk (atoms:list Atom) (i:nat) (c:Cursor) :=
  match atoms with
  | [] => c
  | x::tail => walk tail (S i) (consume c i x)
  end.

Definition shift by_ (c:Cursor) : Cursor :=
  match c with Some (m,i) => Some (m,by_+i) | None => None end.

(* The first bare delimiter of a kind is a threshold: every entering
   width up to that threshold consumes exactly the same first marker. *)
Fixpoint firstBare (kind:bool) (xs:list Atom) : option Marker :=
  match xs with
  | [] => None
  | x::rest =>
    match delimiter x with
    | Some m => if andb (bare m) (if kind then tilde m else negb (tilde m))
                then Some m else firstBare kind rest
    | None => firstBare kind rest
    end
  end.
