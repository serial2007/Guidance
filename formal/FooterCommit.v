(* Follow the actually staged change list to the post-assembly callback.
   The scanner chooses the envelope and the member spans. A JSON result
   cannot give the writer offsets or a replacement for the document. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Native NativeEdit Rendering StringEditor Rank Balance
 Selection Restriction Damage Bridge Reload IndexedRows Pieces Lifetime WriteState
 WriteExec WriteCommit WriteStage SourceCallProgram SourceCall LegacyProgram
 LegacyOwnership Fields Lineage FooterTransfer FieldPositions FieldIntervals
 FooterEnvelope FooterWrites IntermediateSeams StageLineage.
Require Middle Gap EditedBlocks SeamReparse FooterAnchors.

Record Environment:=environment {
 reader:Reader; json:Text->bool*nat; maximum:nat
}.
Definition reached env old b :=
 LegacyProgram.proposal (fun j n=>ownership (changes b) j n (maximum env)) old (output b).
Definition acceptedFields env g f :=
 let '(array,count):=json env (records f) in
 fields (length (positionsOf (reader env) g)) array count (interior f).
Definition patch env b g f :=
 let xs:=positionsOf (reader env) g in
 let ys:=positionsOf (reader env) f in
 let items:=rawFields (interior f) in
 let locate j:=ownerAt (point xs) (length items)
     (ownership (changes b) j 1 (maximum env)) in
 match ys with
 | []=>Some (Change (left f) (token f) [] (Tail (tail f)))
 | _::_=>fieldPlan items (map locate ys) true 1 [] (left f++header (maths f)) (suffix++tail f) end.
Definition resolve env old b :=
 match reached env old b with
 | Some (g,f)=>match acceptedFields env g f with Some _=>patch env b g f | None=>None end
 | None=>None end.
Definition fits cap q:=
 andb (Nat.leb (length (before q)) cap) (Nat.leb (peak q) cap).
Definition applyPatch cap b q :=
 if fits cap q then
   match submitAll (output b) 0 q (Some (0,[])) with
   | Some wire=>built wire (execute (Gap.narrow [] (Middle.storage q)) (tree b)) (changes b)
   | None=>b end
 else b.
Definition repair env :Reconcile:=fun old b=>
 match resolve env old b with
 | Some q=>applyPatch (maximum env) b q | None=>b end.

Lemma ordered reader f :Ordered (positionsOf reader f).
Proof.
 unfold positionsOf. destruct (maths f).
 - unfold formulas. destruct (classified _ _) as [xs t] eqn:E.
   exact (from_receipts _ _ _ (FieldSequence.ordered_row (callbacks reader) xs t
     (proj2 (separated _ _ _ _ E)))).
 - exact (proj1 (proj2 (FooterAnchors.actual _ _))).
Qed.
Definition revised env plan g f :=
 let old:=positionsOf (reader env) g in
 let now:=positionsOf (reader env) f in
 match now with
 | []=>left f++tail f
 | _::_=>left f++header (maths f)++
          encode (FooterAnchors.transfer old (interior f) plan (maximum env) now)++suffix++tail f end.
Theorem field_plan env old b plan g f ranges :
 StageLineage.realizes old b plan ->
 reached env old b=Some (g,f) ->
 acceptedFields env g f=Some ranges ->
 exists q,resolve env old b=Some q /\ before q=output b /\ after q=revised env plan g f /\
   FooterAnchors.contract (positionsOf (reader env) g) (positionsOf (reader env) f)
                          (interior f) plan (maximum env).
Proof.
 intros [_ [_ D]] H A. pose proof (both_readers _ _ _ _ _ H) as K.
 destruct K as [_ [_ [_ [[N [_ [data [T F]]]] _]]]].
 pose proof (data_only _ _ F) as Eq.
 assert (V:encode (rawFields (interior f))=interior f).
 { apply FooterTransfer.scanned_bytes. }
 unfold acceptedFields in A. destruct (json _ _) as [array count] eqn:J.
 pose proof (FooterAnchors.transfer_exact _ _ _ plan (maximum env) _ _ _
    (ordered (reader env) g) (ordered (reader env) f) A) as C.
 destruct (FieldPositions.accepted _ _ _ _ _ A) as [_ [_ [_ [_ [_ [_ [_ L]]]]]]].
 unfold resolve. rewrite H. unfold acceptedFields. rewrite J,A.
 unfold patch,revised. rewrite <-D.
 destruct (actual_plan _ _ plan (maximum env) _ (left f++header (maths f)) (suffix++tail f)
     (ordered (reader env) g) (ordered (reader env) f) L) as [q [P [B R]]].
 destruct (positionsOf (reader env) f) as [|i is_].
 - eexists. split;[reflexivity|]. split;[exact (eq_sym N)|]. split;[reflexivity|exact C].
 - exists q. split;[exact P|]. split.
   + now rewrite B,V,Eq,N,T,<-!app_assoc.
   + split;[unfold FooterAnchors.transfer;now rewrite R,<-!app_assoc|exact C].
Qed.

Theorem patched cap b q :
 agrees b ->before q=output b ->
 agrees (applyPatch cap b q) /\
 (output (applyPatch cap b q)=output b \/ output (applyPatch cap b q)=after q) /\
 (fits cap q=true ->NativeEdit.legal (output b) 0 q ->output (applyPatch cap b q)=after q).
Proof.
 intros A B. unfold applyPatch.
 destruct (fits _ _) eqn:C;[|split;[exact A|split;[now left|discriminate]]].
 destruct (submitAll _ _ _ _) as [wire|] eqn:S.
 - pose proof (EditedBlocks.submission_checked _ _ _ _ _ S) as L.
   rewrite <-B in S,L. rewrite (native_all_edits q L) in S. injection S as <-.
   split.
   + unfold agrees in A|-*. cbn [tree output]. rewrite A,<-B.
     exact (proj2 (Middle.one_source_for_both q L)).
   + split;[now right|reflexivity].
 - split;[exact A|]. split;[now left|]. intros _ L. rewrite <-B in L,S.
   rewrite (native_all_edits q L) in S. discriminate.
Qed.
Print Assumptions field_plan.
Print Assumptions patched.

Require FooterSeams RuleSeam.
Lemma comment_edges kind :
 (exists t,header kind=60::t) /\ (exists t,header kind=t++[91]).
Proof.
 split;[destruct kind;now eexists|].
 exists (firstn (length (header kind)-1) (header kind)). now destruct kind.
Qed.
Lemma removal_safe prefix kind data tail :
 let token:=header kind++data++suffix in
 let p:=Change prefix token [] (Tail tail) in
 NativeEdit.legal (before p) 0 p.
Proof.
 intros token p. cbn [before p NativeEdit.legal Nat.add].
 split.
 - unfold token. destruct (proj1 (comment_edges kind)) as [t ->].
   apply RuleSeam.first_safe;[split;[apply le_bool;reflexivity|discriminate]|now right;left].
 - split;[|exact I].
   rewrite app_assoc,<-length_app.
   assert (E:token=(header kind++data++(93::45::[45]))++[62]) by
     (unfold token;now rewrite <-!app_assoc).
   rewrite E,(app_assoc prefix _ _). apply FooterSeams.preceding.
   split;[apply le_bool;reflexivity|discriminate].
Qed.

Theorem cuts_from_fields env old b plan g f ranges q :
 StageLineage.realizes old b plan ->
 reached env old b=Some (g,f) ->acceptedFields env g f=Some ranges ->
 resolve env old b=Some q ->NativeEdit.legal (output b) 0 q.
Proof.
 intros [_ [_ D]] H A Z.
 destruct (both_readers _ _ _ _ _ H) as [_ [_ [_ [[N [_ [data [T F]]]] _]]]].
 pose proof (data_only _ _ F) as Eq.
 unfold resolve in Z. rewrite H,A in Z. unfold patch in Z. rewrite <-D in Z.
 unfold acceptedFields in A. destruct (json _ _) as [array count].
 destruct (FieldPositions.accepted _ _ _ _ _ A) as [_ [_ [_ [_ [_ [Encoded [_ L]]]]]]].
 pose proof (ordered (reader env) f) as O.
 destruct (positionsOf (reader env) f) as [|i t].
 - injection Z as <-. rewrite N,T. apply removal_safe.
 - destruct (proj2 (comment_edges (maths f))) as [pre M].
   rewrite M,app_assoc in Z.
   pose proof (FooterSeams.field_seams _ _ plan (maximum env) _ (left f++pre) (45::45::62::tail f) q
      (ordered (reader env) g) O L) as R.
   specialize (R Z).
   rewrite Encoded,Eq in R. rewrite N,T,M. rewrite <-!app_assoc in R. rewrite <-!app_assoc. exact R.
Qed.

Definition selectedRepair env old b :=
 if reconcileRequired old (output b) (map WriteState.receipt (changes b)) then repair env old b else b.

Theorem projected env old b plan :
 StageLineage.realizes old b plan ->agrees b ->
 let chosen:=selectedRepair env old b in
 agrees chosen /\ changes chosen=changes b /\
 (output chosen=output b \/
  exists g f rs q,reached env old b=Some (g,f) /\
    acceptedFields env g f=Some rs /\ resolve env old b=Some q /\
    before q=output b /\ after q=output chosen /\
    NativeEdit.legal (output b) 0 q /\
    output chosen=revised env plan g f /\
    FooterAnchors.contract (positionsOf (reader env) g) (positionsOf (reader env) f)
                           (interior f) plan (maximum env)).
Proof.
 intros Applied Good. unfold selectedRepair,repair.
 destruct (reconcileRequired _ _ _);[|auto].
 destruct (reached env old b) as [[g f]|] eqn:H.
 - destruct (acceptedFields env g f) as [rs|] eqn:S.
   + destruct (field_plan _ _ _ _ _ _ _ Applied H S) as [q [E [B [T C]]]].
     rewrite E. pose proof (cuts_from_fields _ _ _ _ _ _ _ _ Applied H S E) as L.
     destruct (patched (maximum env) b q Good B) as [G [_ X]].
     split;[exact G|]. split.
     * unfold applyPatch. destruct (fits _ _);[now destruct (submitAll _ _ _ _)|reflexivity].
     * destruct (fits (maximum env) q) eqn:F.
       -- specialize (X eq_refl L). right. exists g,f,rs,q. rewrite X.
          exact (conj eq_refl (conj S (conj eq_refl (conj B (conj eq_refl (conj L (conj T C))))))).
       -- left. unfold applyPatch. now rewrite F.
   + unfold resolve. rewrite H,S. auto.
 - unfold resolve. rewrite H. auto.
Qed.
Print Assumptions cuts_from_fields.
Print Assumptions projected.
