(* The unquoted spelling is chosen only once, at a complete link.
   Interpret the bracket pair structurally. The reader takes no decoded
   text, wrapping hint or desired label length. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender NativeEdit Damage AuthoringProgram LinkLabel LabelProgram.

Definition wrap (enclosed:bool) (core:Text) :=
 if enclosed then 91::(core++[93]) else core.
Definition readBounded (wire:Text) :=
 match wire with
 | c::tail=>if Nat.eqb c 91 then
   match toClose (length tail) tail with
   | Some (core,93::post)=>Some (wrap true core,post)
   | _=>None end
   else toClose (length wire) wire
 | []=>None end.
Lemma escaped s post :
 readBounded (writeLabel s++93::40::post)=Some (s,40::post).
Proof.
 pose proof (link_round_trip s post) as R. cbv zeta in R.
 pose proof (label_is_not_structure s) as E.
 destruct (writeLabel s) as [|c t];[exact R|].
 destruct E as [H _]. unfold unsafe in H.
 destruct (Nat.eqb c 91) eqn:L;[discriminate|].
 change (readBounded (c::(t++93::40::post))=Some (s,40::post)).
 unfold readBounded.
 rewrite L. exact R.
Qed.

Section Plain.
Variable word digit:nat->bool.
(* QChar::isLetterOrNumber excludes the Markdown syntax alphabet. *)
Definition literal c := Nat.eqb c 38=false /\ unsafe c=false.
Hypothesis alphanumeric : forall c,word c=true -> literal c.
Lemma safe_unit p c n : keepUnit word digit p c n=true -> literal c.
Proof.
 unfold keepUnit. destruct (word c) eqn:W;[intro;now apply alphanumeric|].
 destruct (Nat.eqb c 32) eqn:S.
 - apply eqb_true in S. subst. intro. now split.
 - destruct (Nat.eqb c 126) eqn:T;[|discriminate].
   apply eqb_true in T. subst. intro. now split.
Qed.
Lemma literal_read s post : forall prev fuel, readable word digit prev s=true ->
 length s<fuel -> toClose fuel (s++93::post)=Some (s,post).
Proof.
 induction s as [|c t IH];intros prev [|k] H L;try solve [inversion L];try reflexivity.
 all: cbn [readable] in H;apply andb_iff in H as [P H];
   destruct (safe_unit _ _ _ P) as [A B];
   assert (C:Nat.eqb c 93=false) by
     (unfold unsafe in B;destruct (Nat.eqb c 91),(Nat.eqb c 93);try discriminate;reflexivity);
   cbn [app toClose readAtom];rewrite C,A,B, (IH (Some c) k H (le_S_n _ _ L));reflexivity.
Qed.
Lemma length_room (s post:Text) : length s<length (s++93::post).
Proof. induction s;cbn;auto using le_n_S,le_0_n. Qed.
Lemma direct independent wrapped core post :
 plainLabel word digit independent wrapped core=true ->
 readBounded (wrap wrapped core++93::40::post)=Some (wrap wrapped core,40::post).
Proof.
 intro P. unfold plainLabel in P. destruct (andb _ _) eqn:E;[discriminate|].
 destruct core as [|c t];[discriminate|].
 destruct wrapped.
 - change (readBounded (91::(((c::t)++[93])++93::40::post))=Some (wrap true (c::t),40::post)).
   rewrite <-app_assoc.
   change (match toClose (length ((c::t)++93::93::40::post))
                       ((c::t)++93::93::40::post) with
    | Some (r,93::rest)=>Some (wrap true r,rest)
    | _=>None end = Some (wrap true (c::t),40::post)).
   now rewrite (literal_read (c::t) (93::40::post) None _ P (length_room _ _)).
 - pose proof (literal_read (c::t) (40::post) None _ P (length_room (c::t) (40::post))) as R.
   cbn [readable] in P. apply andb_iff in P as [H _].
   destruct (safe_unit _ _ _ H) as [_ B]. unfold unsafe in B.
   cbn [wrap app]. unfold readBounded.
   destruct (Nat.eqb c 91);[discriminate|exact R].
Qed.
Theorem choice target emptyStyle emptyLabel single marked quoted independent wrapped core post :
 let raw:=wrap wrapped core in
 let direct:=usePlain target emptyLabel emptyStyle single marked quoted
                (plainLabel word digit independent wrapped core) in
 let wire:=if direct then raw else writeLabel raw in
 readBounded (wire++93::40::post)=Some (raw,40::post).
Proof.
 intros raw use wire. unfold wire. destruct use eqn:U;[|apply escaped].
 unfold usePlain in U. apply andb_iff in U as [_ P]. now apply direct with independent.
Qed.
Theorem dependent_scope core : plainLabel word digit false true core=false.
Proof. reflexivity. Qed.
End Plain.
Print Assumptions choice.
Print Assumptions dependent_scope.
