(* A request supplies only the old rank, number of consumed rows and
   replacement. Derive gaps and captured values from the original input.
   No old payload, future snapshot, inverse or output check is an input. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations NativeEdit Rank Balance StringEditor
 Restriction GridCommand RefHistoryProgram RefHistory SeriesProgram
 SparseReplay SeriesProjection TraceHistory.
Set Implicit Arguments.
Section Input.
Variable A:Type.
Record Request := replace { first:nat; count:nat; inserted:list A }.

Fixpoint plan base (doc:list A) (changes:list Request) : option (Schedule A) :=
 match changes with
 | []=>Some (End doc)
 | r::rest=>
   let skip:=first r-base in
   let n:=count r in
   if orb (Nat.ltb (first r) base)
     (orb (Nat.ltb (length doc) (skip+n))
       (orb (Nat.eqb n 0) (Nat.eqb (length (inserted r)) 0)))
   then None else
   let old:=selectSpan doc skip n in
   match plan (first r+n) (skipn (skip+n) doc) rest with
   | None=>None
   | Some q=>Some (RefHistory.Change (firstn skip doc) old old (inserted r) q)
   end
 end.
Fixpoint regions (changes:list Request) :=
 match changes with
 | []=>[]
 | r::tail=>group (first r) (count r) (length (inserted r))::regions tail end.
Fixpoint reference base (doc:list A) (changes:list Request) :=
 match changes with
 | []=>doc
 | r::tail=>
   let skip:=first r-base in
   firstn skip doc++inserted r++
    reference (first r+count r) (skipn (skip+count r) doc) tail
 end.

Theorem exact_plan changes : forall base doc q,
 plan base doc changes=Some q ->
 unitsAt Old q=doc /\ unitsAt Final q=reference base doc changes /\
 windows q Old Final base=regions changes /\
 forall live,legalPlan q Old Final base live (@permissive A).
Proof.
 induction changes as [|r rest IH];intros base doc q H.
 - injection H as H. subst. repeat split.
 - cbn [plan] in H. destruct (Nat.ltb (first r) base) eqn:O;[discriminate|].
   destruct (Nat.ltb (length doc) (first r-base+count r)) eqn:B;[discriminate|].
   destruct (Nat.eqb (count r) 0) eqn:N;[discriminate|].
   destruct (Nat.eqb (length (inserted r)) 0) eqn:L;[discriminate|].
   cbn [orb] in H. destruct (plan _ _ _) as [next|] eqn:E;[|discriminate].
   injection H as H. subst q.
   destruct (IH _ _ next E) as [U [V [M T]]].
   apply less_true,le_bool in B,O.
   destruct (cut_at doc _ _ B) as [pre [old [tail [D [P K]]]]].
   assert (J:base+length pre=first r) by (rewrite P;now apply count_gap).
   cbn [unitsAt choose regions windows reference legalPlan].
   unfold selectSpan. rewrite U,V,D,<-P,<-K.
   rewrite read_prefix,read_after,read_prefix,<-length_app,(app_assoc pre old tail),read_after.
   rewrite J,K,M. split;[now rewrite app_assoc|].
   split;[reflexivity|]. split;[reflexivity|].
   intro live. split;[intro Z;rewrite Z in N;discriminate|].
   split;[intro Z;rewrite Z in L;discriminate|]. now split.
Qed.

Theorem request_matches cap s t r rest q :
 matches s t -> plan 0 (now s) (r::rest)=Some q ->
 let captured:=storeAll (now s) (regions (r::rest)) in
 let next:=applyDescending q 0 (now s) in
 let expected:=reference 0 (now t) (r::rest) in
 matches (historyAt next (firstn cap (captured::back s)) [])
         (historyAt expected (firstn cap (now t::back t)) []).
Proof.
 intros R H cmd next expected. destruct (exact_plan _ _ _ H) as [D [F [B P]]].
 assert (K:transition (now s) q).
 { split;[symmetry;exact D|]. split;[rewrite B;discriminate|apply P]. }
 pose proof (record_matches cap R K) as E.
 unfold record,TraceHistory.save in E. rewrite B,F in E.
 assert (W:expected=reference 0 (now s) (r::rest)) by (unfold expected;now rewrite (proj1 R)).
 rewrite W. exact E.
Qed.
End Input.
Print Assumptions exact_plan.
Print Assumptions request_matches.
