(* BlockWriter::orderedToken -> listPrefix -> append -> writeOwner ->
   finishParagraph -> publishSlice. In particular the item text can be
   empty and both sides can have identical visible content. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering Native NativeEdit StringEditor Rank Balance Bridge
 Damage Restriction ScopeBoundaries IndexedRows ImageLabelProgram ImageLabel ImageNumber
 OwnerPath OwnerReplay SemanticProgram SemanticChange StructuralIntent.
Require ParagraphWire ParagraphProgram Commands.

Fixpoint readDigits (ds:Text) acc :=
 match ds with []=>acc |c::t=>readDigits t (10*acc+c-48) end.
Lemma print_value fuel: forall n tail ds,
 printDigits fuel n tail=Some ds ->readDigits ds 0=readDigits tail n.
Proof.
 induction fuel as [|fuel IH];intros n tail ds P;[discriminate|].
 destruct (ten_parts n) as [D E]. cbn [printDigits] in P.
 destruct (Nat.div n 10) as [|q].
 - injection P as P. subst ds. change (readDigits tail (10*0+(48+Nat.modulo n 10)-48)=readDigits tail n). now rewrite accumulate,E.
 - rewrite (IH _ _ _ P). change (readDigits tail (10*S q+(48+Nat.modulo n 10)-48)=readDigits tail n). now rewrite accumulate,E.
Qed.
Local Opaque limit.

Definition punctuation (suffix:Text) := match suffix with []=>[46]|_=>suffix end.
Definition gap n:=if Nat.ltb n 10 then 32::[32] else [32].

Definition numbered m:=structure false false false false false 0 0 false 0 0 [] [] None m bareBlock.
Definition plain:=numbered None.
Definition decimalRole number:=numbered (Some (1,number)).
