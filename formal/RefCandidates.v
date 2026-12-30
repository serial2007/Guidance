(* Reference candidates use the same relative subtree counts as every
   other rank query. The oracle is a linear walk over the actual inorder
   sequence. The rank field of a previously allocated node is irrelevant. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender NativeEdit Rank FenceLookup RankProgram NativeRank
  Balance ReferenceProgram RefCandidatesProgram.
Set Implicit Arguments.

Fixpoint rowsWith starting (xs:list Item) :=
  match xs with
  | []=>[]
  | (_,hit)::tail=>
    let rest:=rowsWith (S starting) tail in
    if hit then starting::rest else rest
  end.
Lemma append_order xs : forall start suffix,
  rowsWith start (xs++suffix)=rowsWith start xs++rowsWith (start+length xs) suffix.
Proof.
  induction xs as [|[n b] xs IH];intros start tail.
  - now rewrite <-plus_n_O.
  - cbn [app rowsWith length]. rewrite IH,<-plus_n_Sm. now destruct b.
Qed.
Lemma pruned t : possible t=false -> forall start,rowsWith start (order t)=[].
Proof.
  induction t as [|l L i hit r R];[reflexivity|].
  cbn [possible]. destruct (possible l),hit,(possible r);try discriminate.
  intros _ start. cbn [order]. rewrite append_order,L;[|reflexivity].
  cbn [app rowsWith]. apply R. reflexivity.
Qed.
Theorem exact_schedule t : forall start, matching t start=rowsWith start (order t).
Proof.
  induction t as [|l L i b r R];intro start;[reflexivity|].
  destruct (possible (Node l i b r)) eqn:eligible.
  - cbn [matching]. rewrite eligible,L,R. cbn [order].
    rewrite append_order,order_size,plus_one. now destruct b.
  - cbn [matching]. rewrite eligible. symmetry. now apply pruned.
Qed.
Theorem complete_frame t :
  dispatch true true (nodes t) t=rowsWith 0 (order t) /\
  (forall other,other<>nodes t -> dispatch true true other t=[]) /\
  (forall live count,dispatch live false count t=[]).
Proof.
  unfold dispatch. rewrite self_equal,exact_schedule. split;[reflexivity|].
  split;[|intros [];reflexivity].
  intros k N. destruct (Nat.eqb k (nodes t)) eqn:F;[apply eqb_true in F;contradiction|reflexivity].
Qed.

(* Occurrence-based completeness. Rows with the same spelling on either
   side are visited independently, each at its current ordinal. *)
Theorem emit_occurrence t before after n :
  order t=before++(n,true)::after ->
  dispatch true true (nodes t) t =
    rowsWith 0 before ++ length before::rowsWith (S (length before)) after.
Proof. intros E. rewrite (proj1 (complete_frame t)),E,append_order. reflexivity. Qed.
Theorem literal_bracket prefix suffix formats :
  eligible (prefix++91::suffix) formats=true.
Proof.
  unfold eligible. destruct (objectBit formats);[reflexivity|].
  cbn [orb]. induction prefix as [|c rest IH];[reflexivity|].
  cbn [app containsOpen]. rewrite IH. now destruct (Nat.eqb c 91).
Qed.
Theorem rendered_object text earlier later a b :
  orb a b=true -> eligible text (earlier++(a,b)::later)=true.
Proof.
  intro H. unfold eligible.
  induction earlier as [|[x y] xs IH];cbn [app objectBit].
  - now rewrite H.
  - destruct (orb x y);[reflexivity|exact IH].
Qed.
Print Assumptions exact_schedule.
Print Assumptions complete_frame.
Print Assumptions emit_occurrence.
Print Assumptions literal_bracket.
Print Assumptions rendered_object.
