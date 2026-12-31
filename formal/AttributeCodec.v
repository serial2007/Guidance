(* Decode an entire serialized attribute, not a caller-supplied token
   stream. Only source characters are interpreted. The recursive call
   always starts on the original suffix, never on the emitted data. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rank Balance SourceLex ContainerProgram
 SourceMarkup ImageLabelProgram ImageLabel ImageNumber LinkWireProgram
 AttributeNumber ImageTarget MathKernel MathProgram MathRepair.

Lemma no_or a b : orb a b=false -> a=false /\ b=false.
Proof. destruct a,b;intuition discriminate. Qed.
Lemma control c : andb (Nat.leb 9 c) (Nat.leb c 13)=false ->
 Nat.eqb c 9=false /\ between 10 13 c=false /\ Nat.eqb c 10=false /\ Nat.eqb c 13=false.
Proof.
 do 14 (destruct c;[intro H;try discriminate;repeat split|]). intro. repeat split.
Qed.
Lemma pair_gap a c : Nat.eqb c a=false -> Nat.eqb c (S a)=false ->
 between a (S a) c=false.
Proof.
 revert c. induction a as [|a IH];intros [|c] L U;try discriminate;try reflexivity.
 - now destruct c.
 - exact (IH c L U).
Qed.
Definition safeChar title c :=
 Nat.eqb c 34=false /\ Nat.eqb c 36=false /\ Nat.eqb c 92=false /\
 Nat.eqb c 10=false /\ Nat.eqb c 13=false /\ Nat.eqb c 124=false /\ Nat.eqb c 96=false /\
 Nat.eqb c 91=false /\ Nat.eqb c 93=false /\ (title=false -> pathChar c).
Lemma literal c title metadata :
 quoteAttribute c title metadata=false -> Nat.eqb c 38=false /\ safeChar title c.
Proof.
 unfold quoteAttribute. intro G.
 repeat match goal with H:orb _ _=false |- _=>apply no_or in H as [? ?] end.
 match goal with H:andb (Nat.leb 9 c) _ =false |- _=>
  destruct (control c H) as [A [B [C D]]] end.
 assert (V:between 8232 8233 c=false) by (apply (pair_gap 8232 c);assumption).
 unfold safeChar. repeat split;try assumption.
 all:subst title;unfold white,horizontal;fold (between 10 13 c) (between 8192 8202 c);
   repeat match goal with H:andb (negb false) _=false|-_=>cbn [negb andb] in H end;
   repeat match goal with H:?x=false|-context[?x]=>rewrite H end;
   try (unfold between;repeat match goal with H:?x=false|-context[?x]=>rewrite H end);
   reflexivity.
Qed.

Fixpoint safeWire title s :=
 match s with []=>True | c::rest=>safeChar title c /\ safeWire title rest end.
Lemma wire_digits title ds rest : digits ds -> safeWire title rest ->
 safeWire title (ds++rest).
Proof.
 induction ds as [|c ds IH];intros D S;[exact S|].
 destruct D as [A B]. split;[assert (K:quoteAttribute c title false=false);[|exact (proj2 (literal c title false K))]|now apply IH].
 do 58 (destruct c;[try discriminate;now destruct title|]). discriminate.
Qed.
Lemma encoded_safe title metadata s : safeWire title (attribute title metadata s).
Proof.
 unfold attribute. induction s as [|c s IH];[exact I|].
 cbn [flat_map]. unfold attrUnit at 1. destruct (quoteAttribute c title metadata) eqn:A.
 - destruct (quoted_atom c title metadata A) as [ds [P [D _]]].
   rewrite P. cbn [app]. split;[repeat split;reflexivity|].
   split;[repeat split;reflexivity|].
   rewrite <-app_assoc. apply wire_digits;[assumption|]. split;[repeat split;reflexivity|exact IH].
 - split;[exact (proj2 (literal _ _ _ A))|exact IH].
Qed.

Lemma decode_step title metadata c rest fuel :
 decode (S fuel) (attrUnit title metadata c++rest)=c::decode fuel rest.
Proof.
 unfold attrUnit. destruct (quoteAttribute c title metadata) eqn:A.
 - destruct (quoted_atom c title metadata A) as [ds [P [_ E]]].
   rewrite P. cbn [app]. rewrite <-app_assoc.
   change (decode (S fuel) (38::35::ds++59::rest)=c::decode fuel rest).
   cbn [decode]. change (Nat.eqb 38 38) with true. rewrite E.
   replace (S (length ds)+2) with (S (S (S (length ds)))) by now rewrite <-!plus_n_Sm,<-plus_n_O.
   assert (K:forall l:Text,skipn (S (length l)) (l++59::rest)=rest) by
     (induction l;[reflexivity|exact IHl]).
   change (c::decode fuel (skipn (S (length ds)) (ds++59::rest))=c::decode fuel rest).
   now rewrite K.
 - destruct (literal _ _ _ A) as [N _]. cbn [app decode]. now rewrite N.
Qed.

Lemma nonempty_unit title metadata c : attrUnit title metadata c<>[].
Proof.
 unfold attrUnit. destruct (quoteAttribute c title metadata) eqn:A;[|discriminate].
 destruct (quoted_atom c title metadata A) as [ds [E _]]. rewrite E. discriminate.
Qed.
Theorem attribute_round_trip title metadata text :
 entities (attribute title metadata text)=text.
Proof.
 unfold entities. generalize (le_n (length (attribute title metadata text))).
 generalize (length (attribute title metadata text)) at 2 3.
 unfold attribute. induction text as [|c t IH];intros [|n] H;try reflexivity.
 - cbn [flat_map] in H. destruct (attrUnit title metadata c) as [|head remains] eqn:E;
    [exact (False_ind _ (nonempty_unit _ _ _ E))|inversion H].
 - cbn [flat_map]. rewrite decode_step,IH;[reflexivity|].
   cbn [flat_map] in H. destruct (attrUnit title metadata c) as [|head remains] eqn:E;
    [exact (False_ind _ (nonempty_unit _ _ _ E))|].
   apply le_S_n in H. clear -H. induction remains as [|a rest J];[exact H|].
   apply J. exact (le_S_n _ _ (le_S _ _ H)).
Qed.
Print Assumptions attribute_round_trip.
