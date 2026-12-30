(* A local window can replace only paragraphs inside the same logical
   cell. Compare table coordinates and user properties, never Qt indices. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender NativeEdit Operations Rank Balance Rendering Selection
 Restriction Damage TableState TableHistoryProgram.

Lemma rejected_or a b : orb a b=false -> a=false /\ b=false.
Proof. destruct a,b;intuition discriminate. Qed.
Lemma neg_false b : negb b=false -> b=true.
Proof. now destruct b. Qed.
Ltac unpack_bounds :=
 repeat match goal with
 | H:andb _ _=true |- _ => let J:=fresh in apply andb_iff in H as [H J]
 | H:orb _ _=false |- _ => let J:=fresh in apply rejected_or in H as [H J]
 | H:negb _=false |- _ => apply neg_false in H
 | H:Nat.eqb _ _=true |- _ => apply eqb_true in H
 | H:Nat.leb _ _=true |- _ => apply le_bool in H
 end.
Definition common a n b m :=
 blockRank a=blockRank b /\ blockPos a=blockPos b /\ totalBlocks a-n=totalBlocks b-m /\
 grid a=grid b /\
 let x:=atCell a in let y:=atCell b in
 validCell x=true /\ validCell y=true /\ cellRow x=cellRow y /\ cellColumn x=cellColumn y /\
 rowSpan x=rowSpan y /\ columnSpan x=columnSpan y /\ cellProperties x=cellProperties y /\
 blockRank a+n<=endRank x+1 /\ blockRank b+m<=endRank y+1.
Theorem same_group_safe a n b m : sameGroup a n b m=true -> common a n b m.
Proof.
 unfold sameGroup. destruct (displaced _ _ _ _) eqn:D;[discriminate|].
 destruct (otherFrame _ _) eqn:G;[discriminate|].
 intro H. unfold displaced in D. unfold otherFrame in G. unfold compatible in H.
 cbv zeta in H. unpack_bounds. unfold common. cbv zeta. repeat split;try assumption.
 destruct (grid a),(grid b);cbn in *;congruence.
Qed.
Theorem normalized_only_on_agreement a x b y :
 trimNeighbor a x b y=true ->
 x=y /\ sameTable a=true /\ sameTable b=true /\
 x=cellStart (atCell (nextSite a)) /\ common (lead a) 1 (lead b) 1 /\
 common (nextSite a) 1 (nextSite b) 1 /\ nextFormat a=nextFormat b /\
 markerFormat a=markerFormat b.
Proof.
 unfold trimNeighbor. destruct (orb _ _);[discriminate|].
 destruct (orb _ _);[discriminate|]. intro H. unpack_bounds.
 split;[assumption|]. split;[assumption|]. split;[assumption|].
 split;[now symmetry|]. split;[apply same_group_safe;assumption|].
 split;[apply same_group_safe;assumption|auto].
Qed.
Lemma inside_cell bs c stop : extent bs c stop<>0 -> stop<=cellLast c.
Proof.
 destruct bs as [|h t];[intros H;contradiction|].
 cbn [extent]. destruct (negb _);[intros H;contradiction|].
 destruct (orb _ _) eqn:B;[intros H;contradiction|].
 apply rejected_or in B as [_ K]. intro. now apply le_bool,less_true.
Qed.
Theorem contained_route a bs x b cs y i n m :
 cellRoute a bs x b cs y=Some (i,n,m) ->
 i=blockRank b /\ 0<n /\ 0<m /\ x<=cellLast (atCell a) /\
 y<=cellLast (atCell b) /\ common a n b m.
Proof.
 unfold cellRoute. cbv zeta. destruct (useLocal _ _ _ _ _ _) eqn:L;[|discriminate].
 intro E. injection E as E N M. subst i n m.
 unfold useLocal in L. apply andb_iff in L as [P G].
 apply andb_iff in P as [P B]. apply andb_iff in P as [_ A].
 apply le_bool in A,B. split;[reflexivity|]. split;[exact A|]. split;[exact B|].
 split;[apply (inside_cell bs);intro K;rewrite K in A;inversion A|].
 split;[apply (inside_cell cs);intro K;rewrite K in B;inversion B|].
 apply same_group_safe,G.
Qed.

Theorem crossing_requires_document e pos removed added :
 let a:=oldSide e in let b:=newSide e in
 let '(x,y):=normalizeExtent a b (pos+removed) (pos+added) in
 (cellLast (atCell (lead a))<x \/ cellLast (atCell (lead b))<y \/
    grid (lead a)<>grid (lead b) \/ cellRow (atCell (lead a))<>cellRow (atCell (lead b)) \/
    cellColumn (atCell (lead a))<>cellColumn (atCell (lead b))) ->
 exists n m,recordScope e pos removed added=AllFrames n m.
Proof.
 unfold recordScope. cbv zeta.
 destruct (normalizeExtent _ _ _ _) as [x y].
 intro H. destruct (cellRoute _ _ _ _ _ _) as [[[i n] m]|] eqn:S.
 - destruct (contained_route _ _ _ _ _ _ _ _ _ S) as [_ [_ [_ [A [B C]]]]].
   unfold common in C. cbv zeta in C. exfalso.
   destruct H as [L|[R|J]].
   + apply le_bool in L. unfold Nat.ltb in *.
     pose proof (less_false _ _ (proj1 (le_bool _ _) A)) as N. unfold Nat.ltb in N. congruence.
   + apply le_bool in R.
     pose proof (less_false _ _ (proj1 (le_bool _ _) B)) as N. unfold Nat.ltb in N. congruence.
   + tauto.
 - destruct (andb _ _);do 2 eexists;reflexivity.
Qed.
Print Assumptions same_group_safe.
Print Assumptions normalized_only_on_agreement.
Print Assumptions crossing_requires_document.
