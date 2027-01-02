(* Physical input is an arbitrary UTF-16 string. Treat CRLF, CR and
   LF as one logical line break each, preserving the original spelling
   of every retained unit. Neither Unicode line separators nor NUL are
   paragraph terminators at the file boundary. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations Rendering StringEditor NativeEdit
  Restriction Rank Balance.
Set Implicit Arguments.
Require Import WireProgram.
Definition pair x y := andb (Nat.eqb x CR) (Nat.eqb y LF).
Definition logical x := if Nat.eqb x CR then LF else x.
Fixpoint normalized (s:Text) : Text :=
  match s with
  | []=>[]
  | x::rest =>
    match rest with
    | []=>[logical x]
    | y::tail => if pair x y then LF::normalized tail else logical x::normalized rest
    end
  end.

(* At physical end there is no additional implicit unit. On any other
   step the range consumes one code unit or a complete CRLF. *)

Fixpoint advance raw n : Text*Text :=
  match n,raw with
  | 0,_=>([],raw)
  | _,[]=>([],[])
  | S k,_ =>
     let '(one,rest):=consume raw in
     let '(kept,tail):=advance rest k in
     (one++kept,tail)
  end.

Fixpoint localLF (s:Text) :=
  match s with []=>true | x::xs=>if Nat.eqb x CR then false else localLF xs end.

(* Both the tree visitor and change visitor supply an ordered stream
   of unchanged raw slices and newly authored logical units. *)
Inductive Piece := Kept (raw:Text) | Written (logical:Text).
Definition physicalPiece crlf p := match p with
  | Kept raw => raw | Written s=>encodeBreaks crlf s end.
Definition meaning p := match p with
  | Kept raw=>normalized raw | Written s=>s end.
Fixpoint correctPieces pieces : Prop :=
  match pieces with []=>True | Kept _::rest=>correctPieces rest
  | Written s::rest=>localLF s=true /\ correctPieces rest end.
Fixpoint assemble crlf out pieces :=
  match pieces with []=>out
  | p::rest=>assemble crlf (concatenate out (physicalPiece crlf p)) rest end.

Fixpoint route raw p :=
  match p with
  | Tail _=>[Kept raw]
  | Change k d v more=>
    let '(kept,r):=advance raw (length k) in
    let afterDelete:=snd (advance r (length d)) in
    Kept kept::Written v::route afterDelete more
  end.
Fixpoint authorizedLF p : Prop :=
  match p with
  | Tail _=>True
  | Change _ _ v more => localLF v=true /\ authorizedLF more end.

(* A kept chunk is copied as one contiguous run, and any disambiguation
   belongs to the seam between chunks. No change to the chunk is allowed. *)

Require Import Rank Selection Bridge Reload.
(* An arbitrary signed request to advance is interpreted relative to
   the current cursor. An invalid jump must not consume the remainder. *)
Record Cursor := cursor { consumedRaw : Text; unread : Text }.
Definition move c target :=
  let current:=length (normalized (consumedRaw c)) in
  match target with
  | None=>None
  | Some i =>
    let n:=i-current in
    if andb (Nat.leb current i) (Nat.leb n (length (normalized (unread c)))) then
      let '(a,b):=advance (unread c) n in Some (cursor (consumedRaw c++a) b)
    else None
  end.
Definition advanceOrStay c target :=
  match move c target with None=>c | Some next=>next end.

Definition sound c := seam (consumedRaw c) (unread c)=[].

Definition nativeMove c target :=
  match target with
  | None=>None
  | Some i=>
    match seek (unread c) (length (normalized (consumedRaw c))) i with
    | Some (kept,rest)=>Some (cursor (consumedRaw c++kept) rest)
    | None=>None end end.
