(* Table headers are observations by physical rank, not proposed raw
   offsets. The advancing LF cursor never uses the not-found result. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering NativeEdit StringEditor Rank Balance
 Restriction Damage CallbackProgram CallbackRows TableAnchors LegacyProgram
 Fields Lineage FooterTransfer.
Require DelimiterCuts ScopeBoundaries FieldPositions FieldIntervals.

Fixpoint chosen (keep:nat->bool) line (positions:list nat):list nat :=
 match positions with
 | []=>[]
 | a::rest=>let tail:=chosen keep (S line) rest in
            if keep line then a::tail else tail end.
Lemma skip_bound observed positions :forall (past:Text) initial line,
 line=initial+length past ->
 convert initial (past++positions) (headers observed line positions)=
 Some (chosen observed line positions).
Proof.
 induction positions as [|p t IH];intros past initial line E;[reflexivity|].
 cbn [headers chosen]. destruct (observed line) eqn:H.
 - cbn [convert]. assert (A:line-initial=length past) by now rewrite E,sub_plus.
   rewrite A,drop_prefix.
   pose proof (IH [p] line (S line) ltac:(cbn [length];now rewrite <-plus_n_Sm,<-plus_n_O)) as D.
   cbn [app] in D. now rewrite D.
 - pose proof (IH (past++[p]) initial (S line)) as K.
   rewrite length_app,<-app_assoc in K. cbn [length app] in K.
   apply K. now rewrite E,<-plus_n_Sm,<-plus_n_O,<-plus_n_Sm.
Qed.
Lemma includes keep positions :forall line x,
 DelimiterCuts.In x (chosen keep line positions)->DelimiterCuts.In x positions.
Proof.
 induction positions as [|h t IH];intros line x C;[contradiction|].
 cbn [chosen] in C. destruct (keep line).
 - destruct C as [E|M];[now left|right;exact (IH _ _ M)].
 - right. exact (IH _ _ C).
Qed.
Lemma subset keep positions:Ordered positions ->forall line,Ordered (chosen keep line positions).
Proof.
 intro O. induction O as [|p t A B IH];intro line;[constructor|].
 cbn [chosen]. destruct (keep line);[|apply IH].
 constructor;[|apply IH]. intros i G. apply A. exact (includes _ _ _ _ G).
Qed.
Lemma seen_order data:forall cursor,Ordered (starts cursor data).
Proof.
 induction data as [|c t IH];intro cursor;[constructor|].
 cbn [starts]. destruct (Nat.eqb c LF);[|apply IH].
 constructor;[exact (starts_after t (S cursor))|apply IH].
Qed.
Definition anchors keep s:=chosen keep 0 (physicalStarts s).
Theorem actual keep s:
 tableStarts keep s=Some (anchors keep s) /\ Ordered (anchors keep s) /\
 forall i,DelimiterCuts.In i (anchors keep s) ->
 (i=0 \/ DelimiterCuts.In i (starts 0 s)) /\ i<=length s.
Proof.
 split;[exact (skip_bound keep (physicalStarts s) [] 0 0 eq_refl)|].
 split.
 - apply subset. constructor;[exact (starts_after s 0)|apply seen_order].
 - intros i M. pose proof (includes _ _ _ _ M) as R. split;[destruct R as [D|D];[left;now symmetry|now right]|].
   destruct R as [<-|H];[apply le_0_n|exact (before_stop s 0 i H)].
Qed.
Print Assumptions actual.

(* Identical transfer obligations for tables and formula occurrences.
   Validation discharges both the arity and well-delimited hypotheses.
   The JSON decoder supplies no token extents. *)
Definition transfer pos data plan cap next:=
 map (fun j=>inheritAt (point pos) (FieldPositions.rawFields data) plan j cap) next.
Definition contract old next data plan cap :=
 let items:=FieldPositions.rawFields data in
 let mapped:=transfer old data plan cap next in
 reflow (point old) items plan cap next=Some (encode mapped) /\
 (forall j,inserted plan j ->inheritAt (point old) items plan j cap=absent) /\
 (forall pre value post j,items=pre++value::post ->
    point old (length pre)+1<=cap ->
    retained plan (point old (length pre)) j 1 ->
    inheritAt (point old) items plan j cap=value) /\
 (forall h t,mapped=h::t ->scanFields Metadata.top (encode mapped)=rows h t).
Theorem transfer_exact old next data plan cap isArray observed ranges :
 Ordered old ->Ordered next ->
 FieldIntervals.fields (length old) isArray observed data=Some ranges ->
 contract old next data plan cap.
Proof.
 intros O N S.
 destruct (FieldPositions.accepted _ _ _ _ _ S) as [_ [_ [_ [_ [W [_ [_ L]]]]]]].
 assert (A:ascending (point old) (length (FieldPositions.rawFields data)))
   by (rewrite L;now apply native_ranks).
 split;[now apply emit_ordered|]. split;[intros;now apply inserted_default|]. split.
 - intros pre v post j E D R. rewrite E in A|-*. exact (@surviving_spelling _ _ _ _ _ _ _ A D R).
 - intros h t E. unfold transfer in *.
   pose proof (all_records (point old) _ plan cap W next) as F.
   rewrite E in F|-*. now apply all_items.
Qed.

Theorem tables detect data plan cap isArray observed ranges :
 let old:=EditRender.before plan in let now:=EditRender.after plan in
 let l:=anchors (detect old) old in let r:=anchors (detect now) now in
 FieldIntervals.fields (length l) isArray observed data=Some ranges ->
 tableStarts (detect old) old=Some l /\ tableStarts (detect now) now=Some r /\
 contract l r data plan cap.
Proof.
 intros old now l r G.
 destruct (actual (detect old) old) as [X [A _]].
 destruct (actual (detect now) now) as [Y [B _]].
 split;[exact X|]. split;[exact Y|]. exact (transfer_exact _ _ _ _ _ _ _ _ A B G).
Qed.
Theorem formulas read beforeParts beforeTail afterParts afterTail data plan cap isArray observed ranges :
 FieldSequence.separated beforeParts beforeTail ->
 FieldSequence.separated afterParts afterTail ->
 let old:=FooterTransfer.anchors read beforeParts beforeTail in
 let now:=FooterTransfer.anchors read afterParts afterTail in
 FieldIntervals.fields (length old) isArray observed data=Some ranges ->
 contract old now data plan cap.
Proof.
 intros B A old now G.
 exact (transfer_exact old now data plan cap isArray observed ranges
        (from_receipts _ _ _ (FieldSequence.ordered_row read _ _ B))
        (from_receipts _ _ _ (FieldSequence.ordered_row read _ _ A)) G).
Qed.
Print Assumptions tables.
Print Assumptions formulas.
