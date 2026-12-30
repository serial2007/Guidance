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
Lemma together l r : clean l -> clean r -> clean (l++r).
Proof.
 induction l as [|c l IH];[now intros|].
 intros [A B] R. split;[exact A|now apply IH].
Qed.
Theorem label_is_not_structure s : clean (writeLabel s).
Proof.
 induction s as [|c tail IH];[exact I|]. cbn [writeLabel].
 apply together;[exact (proj2 (atomic_label c []))|exact IH].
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
Lemma read_until s post : forall fuel, length (writeLabel s)<fuel ->
 toClose fuel (writeLabel s++93::post)=Some (s,post).
Proof.
 induction s as [|c t IH];intros [|k] H;try solve [inversion H].
 - reflexivity.
 - cbn [writeLabel] in *. rewrite <-app_assoc.
   destruct (atom_head c) as [h [tail [E B]]].
   pose proof (proj1 (atomic_label c (writeLabel t++93::post))) as A.
   rewrite E in A,H |- *. cbn [toClose app] in A |- *.
   rewrite B,A,IH;[reflexivity|].
   cbn [length app] in H. apply le_S_n in H.
   clear -H. induction tail as [|a rest J];[exact H|].
   apply J. exact (le_S_n _ _ (le_S _ _ H)).
Qed.
Theorem link_round_trip s post :
 let rest:=40::post in
 let wire:=writeLabel s++93::rest in
 toClose (length wire) wire=Some (s,rest).
Proof.
 intros rest wire. unfold wire. apply read_until.
 rewrite length_app. generalize (length (writeLabel s)).
 intro n. induction n;cbn;auto using le_n_S,le_0_n.
Qed.
Print Assumptions atomic_label.
Print Assumptions label_is_not_structure.
Print Assumptions link_round_trip.
