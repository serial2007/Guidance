(* The inline label has its own lexical layer. Reject syntax characters
   before reading references. Decoded characters never re-enter that
   layer: a literal entity spelling cannot acquire a second meaning. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender NativeEdit AuthoringProgram.

Fixpoint decimal digits (wire:Text) : option (nat*Text) :=
 match wire with
 | []=>None
 | c::more=>
   if Nat.eqb c 59 then Some (digits,more)
   else if andb (Nat.leb 48 c) (Nat.leb c 57)
        then decimal (10*digits+(c-48)) more
        else None
 end.
Definition unsafe c :=
 orb (Nat.eqb c 91) (orb (Nat.eqb c 93) (orb (Nat.eqb c 124) (Nat.eqb c 92))).
Definition readAtom (s:Text) :=
 match s with
 | []=>None
 | c::t=>if Nat.eqb c 38 then
           match t with 35::tail=>decimal 0 tail | _=>None end
         else if unsafe c then None else Some (c,t)
 end.
Fixpoint clean (wire:Text) :=
 match wire with []=>True | c::more=>unsafe c=false /\ clean more end.

Lemma atomic_label c suffix :
 readAtom (labelUnit c++suffix)=Some (c,suffix) /\ clean (labelUnit c).
Proof.
 unfold labelUnit.
 repeat match goal with
 | |- context [if Nat.eqb c ?d then _ else _] =>
   let E:=fresh "E" in destruct (Nat.eqb c d) eqn:E;
   [apply eqb_true in E;subst c;split;[reflexivity|repeat split]|]
 end.
 cbn [app readAtom clean]. unfold unsafe.
 repeat match goal with H:Nat.eqb c ?d=false |- _=>rewrite H end.
 split;[reflexivity|now split].
Qed.

(* An independent reader stops on the first unquoted closing bracket.
   It takes no label length or expected payload. *)
Fixpoint toClose fuel wire : option (Text*Text) :=
 match fuel with
 | 0=>None
 | S more=>
   match wire with
   | []=>None
   | c::tail=>if Nat.eqb c 93 then Some ([],tail) else
      match readAtom wire with
      | Some (x,t)=>match toClose more t with
         | Some (xs,post)=>Some (x::xs,post) | None=>None end
      | None=>None end
   end
 end.
Lemma enough c : labelUnit c<>[].
Proof.
 intro N. pose proof (proj1 (atomic_label c [])) as H. rewrite N in H. discriminate.
Qed.
Lemma atom_head c : exists h tail, labelUnit c=h::tail /\ Nat.eqb h 93=false.
Proof.
 pose proof (proj2 (atomic_label c [])) as H. destruct (labelUnit c) as [|h t] eqn:E.
 - exfalso;exact (enough c E).
 - destruct H as [H _]. exists h,t. split;[reflexivity|]. unfold unsafe in H.
   destruct (Nat.eqb h 91),(Nat.eqb h 93);try discriminate;reflexivity.
Qed.
