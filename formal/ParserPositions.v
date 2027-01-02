(* Reconstruct InlineRows::shield's lead-byte walk. A virtual entry for
   a low surrogate keeps the source rank; it is never a byte address.
   This list is a proof device, not a C++ per-character allocation. *)
From Corelib Require Import Lists.ListDef Init.Nat.
Require Import EditRender Operations Rank Balance StringEditor Restriction
 InlineProgram InlineScope ScopeBoundaries ParserBytesProgram ParserBytes.
Set Implicit Arguments.
Local Set Warnings "-abstract-large-number".

Definition Slot := option (nat*nat).
Definition slots p b : list Slot :=
 match increment b with 0=>[] | 1=>[Some (p,b)] | _=>Some (p,b)::None::[] end.
Fixpoint walk p bs :=
 match bs with []=>[] | b::t=>slots p b++walk (S p) t end.

Definition ascii c:=if Nat.ltb c 128 then Some c else None.
Definition asAscii (v:Slot):=match v with None=>None | Some (_,c)=>ascii c end.
Definition plain (bs:Text) p:=map asAscii (walk p bs).

(* A legal boundary before an ASCII punctuation mark cannot bisect a
   scalar. This includes an unpaired high surrogate immediately before
   the punctuation, and does not use a well-formed-input restriction. *)

Definition position (ss:list Slot) i :=
 match skipn i ss with []=>None | entry::_=>entry end.
Definition byteFor bs i :=
 match position (walk 0 bs) i with
 | None=>length bs | Some (pos,_)=>pos end.

Definition boundary l c:=forall p h,l=p++[h] -> pair h c=false.
