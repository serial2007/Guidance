(* The field reader bounds image geometry. An attribute entity instead
   reconstructs the unbounded decimal value before checking the scalar.
   Share the actual digit loop, not the geometry clamp. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rank Balance Bridge Restriction StringEditor
 SourceLex MathProgram SourceMarkup ImageLabelProgram ImageLabel ImageNumber
 LinkWireProgram.

Lemma ten_comm n : n*10=10*n.
Proof.
 induction n;[reflexivity|]. rewrite (times_step 10 n).
 change (10+n*10=10*n+10). now rewrite IHn,comm.
Qed.
Lemma one_digit q r rest : r<=9 ->
 numeric 10 q ((48+r)::rest)=numeric 10 (10*q+r) rest.
Proof.
 intro H. cbn [numeric]. rewrite ten_comm.
 do 10 (destruct r as [|r];[reflexivity|]).
 do 9 apply le_S_n in H. inversion H.
Qed.
Lemma digits_numeric fuel : forall n tail ds, 0<n ->
 printDigits fuel n tail=Some ds ->
 numeric 10 0 ds=numeric 10 n tail.
Proof.
 induction fuel as [|k IH];intros n tail ds P H;[discriminate|].
 destruct (ten_parts n) as [R E]. cbn [printDigits] in H.
 destruct (Nat.div n 10) as [|q] eqn:Q.
 - injection H as H. subst ds. transitivity (numeric 10 (10*0+Nat.modulo n 10) tail);[exact (one_digit 0 _ _ R)|now rewrite E].
 - rewrite (IH (S q) _ ds (le_n_S _ _ (le_0_n _)) H). transitivity (numeric 10 (10*(S q)+Nat.modulo n 10) tail);[exact (one_digit (S q) _ _ R)|now rewrite E].
Qed.

Lemma split_or a b : orb a b=true -> a=true \/ b=true.
Proof. destruct a,b;intuition discriminate. Qed.
Lemma split_and a b : andb a b=true -> a=true /\ b=true.
Proof. destruct a,b;intuition discriminate. Qed.
Lemma quote_range c title metadata :
 quoteAttribute c title metadata=true -> 0<c /\ c<=12288.
Proof.
 unfold quoteAttribute. intro H.
 repeat match goal with
 | H:orb _ _=true |- _=>apply split_or in H as [H|H]
 | H:andb _ _=true |- _=>apply split_and in H as [? ?]
 end;
 try match goal with H:Nat.eqb c _=true |- _=>
  apply eqb_true in H;subst c;split;apply le_bool;reflexivity end;
 match goal with L:Nat.leb ?a c=true,U:Nat.leb c ?b=true |- _=>
   apply le_bool in L,U;split;
    [eapply trans;[|exact L]|eapply trans;[exact U|]];apply le_bool;reflexivity end.
Qed.
Lemma fits_scalar c : 0<c -> c<=12288 -> scalar c=[c].
Proof.
 intros P U.
 assert (K:c<55296). { eapply trans;[apply le_n_S;exact U|apply le_bool;reflexivity]. }
 assert (E:Nat.leb 55296 c=false).
 { destruct (Nat.leb 55296 c) eqn:Q;[|reflexivity].
   apply le_bool in Q. exfalso. exact (no_cycle (trans K Q)). }
 assert (M:c<65536). { eapply trans;[exact K|apply le_bool;reflexivity]. }
 assert (N:c<=1114111).
 { eapply trans;[exact U|]. apply le_bool. reflexivity. }
 apply le_bool,less_false in N. apply le_bool in M. change (Nat.ltb c 65536=true) in M.
 unfold scalar,between. rewrite E,N,M. destruct c;[inversion P|reflexivity].
Qed.
Lemma find_end ds : digits ds ->
 forall rest n, length ds<n ->
 findText [59] (firstn n (ds++59::rest))=Some (length ds).
Proof.
 induction ds as [|d t IH];intros D rest [|n] L;try solve [inversion L].
 - reflexivity.
 - destruct D as [U V]. apply le_S_n in L.
   specialize (IH V rest n L).
   change (findText [59] (d::firstn n (t++59::rest))=Some (S (length t))).
   assert (A:starts [59] (d::firstn n (t++59::rest))=false).
   { do 58 (destruct d;[try discriminate;reflexivity|]). discriminate. }
   cbn [findText]. rewrite A,IH. reflexivity.
Qed.
Lemma decimal_name ds : digits ds -> length ds<=5 ->
 entityName (35::ds)=numeric 10 0 ds.
Proof.
 intros D L. assert (K:headIs (fun c=>Nat.eqb (lowerChar c) 120) ds=false).
 { destruct ds as [|d t];[reflexivity|]. destruct D as [U _].
   do 58 (destruct d;[try discriminate;reflexivity|]). discriminate. }
 assert (A:length ds<=7) by (now apply le_S,le_S).
 apply le_bool in A. cbn [entityName]. rewrite K. cbn beta iota. now rewrite A.
Qed.

Theorem decimal_atom c : 0<c -> c<limit 5 -> scalar c=[c] ->
 exists ds, printDigits 5 c []=Some ds /\ digits ds /\
 forall rest, entity (35::ds++59::rest)=Some (S (length ds)+2,[c]).
Proof.
 intros P L Scalar.
 destruct (print_correct 5 c [] P L) as [ds [E [D [_ [M _]]]]].
 rewrite ScopeBoundaries.append_nil in E. exists ds. split;[exact E|].
 split;[exact D|]. intro rest.
 assert (N:numeric 10 0 ds=[c]).
 { rewrite (digits_numeric 5 c [] ds P E). exact Scalar. }
 assert (F:findText [59] (firstn (NativeEntities.referenceLimit-1) (35::ds++59::rest))=
           Some (S (length ds))).
 { assert (K:length ds<32) by (eapply trans;[apply le_n_S;exact M|apply le_bool;reflexivity]).
   pose proof (find_end ds D rest 32 K) as A.
   change (bump 1 (findText [59] (firstn 32 (ds++59::rest)))=Some (S (length ds))).
   now rewrite A. }
 unfold entity. rewrite F. cbn [firstn]. rewrite keep_prefix,decimal_name,N;try assumption.
 destruct c;[inversion P|reflexivity].
Qed.
Theorem quoted_atom c title metadata : quoteAttribute c title metadata=true ->
 exists ds, printDigits 5 c []=Some ds /\ digits ds /\
 forall rest, entity (35::ds++59::rest)=Some (S (length ds)+2,[c]).
Proof.
 intro H. destruct (quote_range _ _ _ H) as [P U].
 apply decimal_atom;[exact P| |exact (fits_scalar _ P U)].
 eapply trans;[apply le_n_S;exact U|apply le_bool;reflexivity].
Qed.
Print Assumptions quoted_atom.
