(* Only the wire is passed to this scanner. It need not know where each
   fragment, font, emphasis or link run ended. A decimal escape is consumed
   exactly once and its introduced ampersand cannot be a list marker. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor Rank Balance Bridge Selection Damage
 NativeEdit SourceLex SourceMarkup ContainerProgram ImageLabelProgram ImageNumber AttributeNumber
 ParagraphKernel ParagraphProgram.
Require ImageTarget ScopeBoundaries.
Definition enabled c t:=orb (negb (Nat.eqb (extendedWidth (c::t)) 0)) (protectEdge false c).
Lemma allowed c : pad c=true \/ letter c=true \/ digit c=true \/ opening c=true ->
 0<c /\ c<limit 5 /\ scalar c=[c].
Proof.
 unfold pad,letter,digit,opening. intros [H|[H|[H|H]]];
 repeat match goal with
 | H:orb _ _=true |- _=>apply split_or in H as [H|H]
 | H:andb _ _=true |- _=>apply split_and in H as [? ?]
 end;
 try match goal with H:Nat.eqb c _=true|-_=>apply eqb_true in H;subst c;
     split;[apply le_bool;reflexivity|split;[apply le_bool;reflexivity|reflexivity]] end;
 match goal with L:Nat.leb ?a c=true,U:Nat.leb c ?b=true |- _=>
  apply le_bool in L,U;
  assert (P:0<c) by (eapply trans;[|exact L];apply le_bool;reflexivity);
  split;[exact P|];split;
  [eapply trans;[apply le_n_S;exact U|apply le_bool;reflexivity]
  |apply fits_scalar;[exact P|eapply trans;[exact U|apply le_bool;reflexivity]]] end.
Qed.
Lemma accepted_head c t : extendedWidth (c::t)<>0 ->
 letter c=true \/ digit c=true \/ opening c=true.
Proof.
 destruct t as [|x [|y t]];try contradiction.
 cbn [extendedWidth]. destruct (skipn _ _) as [|u [|v s]];try contradiction.
 destruct (andb _ _) eqn:H;[|contradiction]. intro.
 apply andb_iff in H as [_ H]. unfold extended in H.
 destruct (letter c) eqn:L;[auto|]. apply andb_iff in H as [_ H].
 unfold opening. destruct (Nat.eqb c 40);[auto|]. destruct (Nat.eqb c 65288);[auto|].
 apply andb_iff in H. intuition.
Qed.
Lemma enabled_bounds c t : enabled c t=true -> 0<c /\ c<limit 5 /\ scalar c=[c].
Proof.
 unfold enabled. intros H. apply allowed. apply split_or in H as [H|H];[right|now left].
 apply (accepted_head c t). intros K. now rewrite K in H.
Qed.
Lemma head_quoted c tail : enabled c tail=true -> protectHead (c::tail)=edgeEntity c++tail.
Proof.
 intro H. change ((if enabled c tail then edgeEntity c++tail else c::tail)=edgeEntity c++tail). now rewrite H.
Qed.
Lemma inert_entity rest : candidate (38::35::rest)=0 /\ quoteLength (38::35::rest)=0 /\
 listLength (38::35::rest)=0.
Proof. destruct rest;repeat split;reflexivity. Qed.
Theorem protected_literal refs prior c t : enabled c t=true ->
 let s:=protectHead (c::t) in
 candidate s=0 /\ quoteLength s=0 /\ listLength s=0 /\
 nextToken refs prior s=take (length (edgeEntity c)) (TextRun [c]) /\
 skipn (length (edgeEntity c)) s=t.
Proof.
 intros H s. unfold s. rewrite (head_quoted _ _ H),drop_prefix.
 destruct (enabled_bounds c t H) as [P [L Q]].
 destruct (decimal_atom c P L Q) as [ds [D [_ A]]]. unfold edgeEntity. rewrite D.
 cbn [app]. rewrite <-app_assoc. destruct (inert_entity (ds++[59]++t)) as [X [Y Z]].
 split;[exact X|]. split;[exact Y|]. split;[exact Z|]. split;[|reflexivity].
 change (match entity (35::ds++59::t) with Some (n,data)=>take n (TextRun data) |None=>text1 38 end=
         take (S (S (length (ds++[59])))) (TextRun [c])).
 rewrite A,length_app. cbn [length]. now rewrite <-!plus_n_Sm,<-!plus_n_O.
Qed.
Theorem tail_quoted c t refs prior : pad c=true ->
 protectTail (t++[c])=t++edgeEntity c /\
 forall after,nextToken refs prior (edgeEntity c++after)=take (length (edgeEntity c)) (TextRun [c]).
Proof.
 intros H. split.
 - unfold protectTail. rewrite ImageTarget.back_join. change
   ((if protectEdge false c then reverseText (reverseText t)++edgeEntity c else t++[c])=t++edgeEntity c).
   unfold protectEdge. now rewrite H,ImageTarget.back_twice.
 - intro rest. assert (E:enabled c rest=true).
   { unfold enabled,protectEdge. rewrite H. now destruct (negb _). }
   pose proof (protected_literal refs prior c rest E) as V.
   cbn zeta in V. rewrite (head_quoted _ _ E) in V. apply V.
Qed.
Theorem quick_sound ss : ready ss=false -> forall pre s tail,
 ss=pre++s::tail -> candidate s=0.
Proof.
 intros H pre s tail ->. unfold ready in H.
 induction pre as [|p pre IH];cbn [any app] in H.
 - destruct (Nat.eqb _ _) eqn:E;[apply eqb_true,E|discriminate].
 - destruct (negb _) eqn:E;[discriminate|exact (IH H)].
Qed.
Print Assumptions protected_literal.
Print Assumptions tail_quoted.
Print Assumptions quick_sound.
