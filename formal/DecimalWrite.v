(* Decimal digits are part of the compared role, not the paragraph's
   glyphs. The native reader admits at most nine digits. Use that domain
   explicitly for the read-after-write theorem. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering Native NativeEdit StringEditor Rank Balance Bridge
 Damage Selection Restriction ScopeBoundaries IndexedRows ImageLabelProgram ImageLabel ImageNumber
 OwnerPath OwnerReplay SemanticProgram SemanticChange StructuralIntent NumberedParagraph.
Require DelimiterCuts DelimiterCompetition ParagraphWire ParagraphProgram ContainerProgram SemanticProjection
 SourceSurvival PageUpdate.
Local Opaque limit.
Lemma more_space fuel:forall n prefix ds,
 printDigits fuel n prefix=Some ds ->printDigits (S fuel) n prefix=Some ds.
Proof.
 induction fuel as [|fuel IH];intros n pre ds H;[discriminate|].
 cbn [printDigits] in H|-*. destruct (Nat.eqb (Nat.div n 10) 0);[exact H|].
 exact (IH _ _ _ H).
Qed.
Lemma written n:n<limit 9 ->
 exists ds,numberText n=Some ds /\ digits ds /\ 1<=length ds /\
    length ds<=9 /\ readDigits ds 0=n.
Proof.
 intro K. destruct n.
 - exists [48]. repeat split;repeat constructor.
 - destruct (print_correct 9 (S n) [] (le_n_S _ _ (le_0_n _)) K) as [ds [P [D [L [B _]]]]].
   rewrite append_nil in P. exists ds. split;[apply more_space,P|]. split;[exact D|].
   split;[exact L|]. split;[exact B|exact (print_value _ _ _ _ P)].
Qed.
Lemma decimal_count ds:digits ds ->forall k tail,length ds<=k ->
 ContainerProgram.decimalHead k (ds++46::tail)=length ds.
Proof.
 induction ds as [|x t IH];intros D [|k] tail H;try reflexivity;try solve [inversion H].
 destruct D as [A B]. unfold ImageLabelProgram.digit in A.
 cbn [ContainerProgram.decimalHead app length]. rewrite A. f_equal.
 now apply IH;[exact B|apply le_S_n].
Qed.
Lemma mark_width c t:
 digits (c::t) ->length (c::t)<=9 -> forall tail,
 ContainerProgram.markLength ((c::t)++46::tail)=S (length (c::t)).
Proof.
 intros D B tail. pose proof (decimal_count _ D _ tail B) as Q.
 assert (E:ContainerProgram.markLength ((c::t)++46::tail)=
   let n:=ContainerProgram.decimalHead 9 ((c::t)++46::tail) in
   if Nat.eqb n 0 then 0 else
     match skipn n ((c::t)++46::tail) with 46::_ | 41::_=>S n|_=>0 end).
 { destruct D as [A _]. do 46 (destruct c;[discriminate|]). reflexivity. }
 rewrite E,Q. cbv zeta. rewrite drop_prefix. reflexivity.
Qed.

Definition prefix ds n check:=ds++46::gap n++check.
Definition result tabs parent ds n check :=
 ParagraphProgram.prefix tabs parent++prefix ds n check.
Definition numberedRow s style marker :=
 structure (literal s) (code s) (rule s) (priorCode s) (priorList s) (heading s) (task s) (hard s) (quote s)
           (indentation s) (language s) (paragraph s) (cell s) (Some (style,marker)) (decoration s).
Lemma list_read ds n rest:
 digits ds -> 1<=length ds -> length ds<=9 ->
 let line:=prefix ds n rest in
 ContainerProgram.markLength line=S (length ds) /\
 0<ContainerProgram.listLength line /\
 selected line 0 (length ds)=ds.
Proof.
 intros D L B line. destruct ds as [|c t];[inversion L|].
 assert (A:ContainerProgram.markLength line=S (length (c::t))) by now apply mark_width.
 split;[exact A|]. split.
 - assert (P:Nat.eqb c 9=false).
   { destruct D as [K _]. destruct (Nat.eqb c 9) eqn:E;[apply eqb_true in E;subst;discriminate|reflexivity]. }
   assert (U:ContainerProgram.whitespace true line=0).
   { unfold line,prefix. cbn [app ContainerProgram.whitespace]. now rewrite P. }
   unfold ContainerProgram.listLength. rewrite U. change (skipn 0 line) with line. rewrite A.
   replace (skipn (0+S (length (c::t))) line) with (gap n++rest).
   + cbn [Nat.eqb]. unfold gap. destruct (Nat.ltb n 10);cbn [ContainerProgram.whitespace ContainerProgram.horizontal app];
     apply le_n_S,le_0_n.
   + unfold line,prefix.
     change (gap n++rest=skipn (S (length (c::t))) ((c::t)++46::gap n++rest)).
     rewrite DelimiterCompetition.skip_next,drop_prefix. reflexivity.
 - unfold line,prefix,selected. change (firstn (length (c::t)) ((c::t)++46::gap n++rest)=c::t).
   apply keep_prefix.
Qed.

(* A live numbered row must not retain the unnumbered spelling of
   ANY number of previously reparsed blocks, even an empty result. *)
