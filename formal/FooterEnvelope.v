(* Bind both occurrence scans to the two bodies obtained by the actual
   footer readers. The lexical split of each body is an observation;
   no old or new list of positions is an input to the theorem. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Selection Restriction Damage Bridge Reload ScopeBoundaries Fields Lineage
 LegacyProgram LegacyOwnership FooterTransfer FieldPositions FieldIntervals.
Require FieldAssembly FieldSequence FooterAnchors CellShieldProgram CallbackProgram
 TableAnchors.

Record Reader:=reader {
 callbacks:CallbackProgram.Reader;
 parts:Text->list FieldAssembly.Part;
 table:Text->nat->bool
}.
Definition classified r body:=FieldAssembly.assemble [] (parts r body).
Definition formulas r body:=
 let '(xs,t):=classified r body in FooterTransfer.anchors (callbacks r) xs t.
Definition positionsOf r f :=
 if maths f then formulas r (body f)
 else FooterAnchors.anchors (table r (body f)) (body f).
Definition faithful r f :=
 maths f=true -> FieldAssembly.flatten (parts r (body f))=body f.
Lemma separated r body xs t :
 classified r body=(xs,t) ->
 CellShieldProgram.row xs t=FieldAssembly.flatten (parts r body) /\
 FieldSequence.separated xs t.
Proof.
 intro H. destruct (FieldAssembly.preserved [] _ _ _ H) as [R S].
 split;[exact R|apply S;exact I].
Qed.
Theorem scanned_body r f :
 faithful r f ->
 Ordered (positionsOf r f) /\
 (if maths f then CellShieldProgram.row (fst (classified r (body f))) (snd (classified r (body f)))=body f
  else TableAnchors.tableStarts (table r (body f)) (body f)=Some (positionsOf r f)).
Proof.
 intro F. unfold positionsOf. destruct (maths f) eqn:M.
 - unfold formulas. destruct (classified r (body f)) as [xs t] eqn:E.
   destruct (separated _ _ _ _ E) as [R S].
   split;[exact (from_receipts _ _ _ (FieldSequence.ordered_row (callbacks r) _ _ S))|].
   cbn [fst snd]. now rewrite R,F.
 - destruct (FooterAnchors.actual (table r (body f)) (body f)) as [H [A _]]. auto.
Qed.

Definition interior f :=selected (records f) 1 (length (records f)-2).
Lemma data_only f d :
 records f=91::d++[93] ->interior f=d.
Proof.
 intro E. unfold interior. rewrite E. cbn [length]. rewrite length_app.
 cbn [length]. rewrite <-plus_n_Sm,<-plus_n_O.
 assert (K:forall n,S (S n)-2=n) by (intros [|n];reflexivity). rewrite K. apply keep_prefix.
Qed.
Definition preserved g f r plan cap data :=
 let old:=positionsOf r g in let new:=positionsOf r f in
 let values:=rawFields data in
 let moved:=FooterAnchors.transfer old data plan cap new in
 FooterAnchors.contract old new data plan cap /\
 match new with
 | []=>revise plan cap f old new values=Some (left f++tail f)
 | _::_=>revise plan cap f old new values=
   Some (left f++header (maths f)++encode moved++suffix++tail f)
 end.
Theorem both_kinds r plan cap g f isArray count ranges :
 proposal (positions plan cap) (before plan) (after plan)=Some (g,f) ->
 faithful r g -> faithful r f ->
 let data:=interior f in let old:=positionsOf r g in let fresh:=positionsOf r f in
 fields (length old) isArray count data=Some ranges ->
 ranges=indexed 1 (rawFields data) /\
 length (rawFields data)=length old /\ wellDelimited (rawFields data) /\
 records f=91::data++[93] /\
 after plan=left f++header (maths f)++data++suffix++tail f /\
 preserved g f r plan cap data /\
 (forall payload,let start:=length (left f++header (maths f)) in
   let written:=splice (after plan) start (length data) payload in
   written=left f++header (maths f)++payload++suffix++tail f /\
   splice written start (length payload) data=after plan).
Proof.
 intros P G F data old fresh V.
 destruct (both_readers _ _ _ _ _ P) as [_ [_ [_ [[E [_ [d [D R]]]] _]]]].
 assert (K:d=data) by (symmetry;apply data_only,R). subst d.
 destruct (FieldPositions.accepted _ _ _ _ _ V) as [_ [_ [_ [_ [W [_ [A L]]]]]]].
 pose proof (FooterAnchors.transfer_exact _ _ _ plan cap _ _ _
     (proj1 (scanned_body _ _ G)) (proj1 (scanned_body _ _ F)) V) as T.
 assert (J:after plan=left f++header (maths f)++data++suffix++tail f)
   by now rewrite E,D,<-!app_assoc.
 split;[exact A|]. split;[exact L|]. split;[exact W|]. split;[exact R|].
 split;[exact J|]. split.
 - split;[exact T|]. unfold revise. fold fresh. fold old.
   pose proof (proj1 T) as U. fold old fresh in U. destruct fresh as [|z zs];[reflexivity|].
   now rewrite U.
 - intro payload. rewrite J,app_assoc. cbv zeta.
   now rewrite !write_exact,<-!app_assoc.
Qed.
Print Assumptions both_kinds.
