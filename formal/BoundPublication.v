(* Complete the gap between local re-reads and the persistent document.
   The stricter inputs describe the state, not successful calls to the
   range builder, stage, or commit. There is no supplied output root. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Native NativeEdit Operations Rendering StringEditor
 Selection Restriction Rank Balance Damage Origins IndexedRows Pieces Reload Lifetime
 Outside KeptRuns GrantProgram SourceCall SourceCallProgram WriteState WriteExec
 WriteCommit WriteStage BlockWriteProgram EditedProgram EditedBlocks BlockCommit
 ReceiptProgram ReceiptSelection ReceiptPublication ReceiptProgress Edges
 IntermediateSeams AdjacentOwners OwnerAcceptance.

Definition encodableAt old (emit:Export) b :=
 seam old (fst (extent b))=true /\ seam old (snd (extent b))=true /\
 scalarInput (emit b)=true.

Lemma coordinates old emit bs : forall x,
 chain (length old) x (outputs emit bs) ->
 (forall b,member b bs->encodableAt old emit b) ->
 let p:=interpretation old x (outputs emit bs) in
 removals p /\ cleanInputs p /\ NativeEdit.legal old x p.
Proof.
 induction bs as [|b t IH];intros x C E;[cbn;auto|].
 destruct C as [A [Z [L T]]].
 pose proof (E b (or_introl eq_refl)) as [X [Y V]].
 destruct (IH _ T (fun u H=>E u (or_intror H))) as [R [S K]].
 set (a:=fst (extent b)) in *. set (z:=snd (extent b)) in *.
 assert (D:a<=z) by exact (trans (le_S _ _ (le_n a)) Z).
 pose proof (split_order _ _ (proj1 (le_bool _ _) A)) as P.
 pose proof (split_order _ _ (proj1 (le_bool _ _) D)) as Q.
 assert (M:length (selected old x (a-x))=a-x).
 { apply selected_size. rewrite P. apply le_bool. exact (trans D L). }
 assert (N:length (selected old a (z-a))=z-a).
 { apply selected_size. rewrite Q. now apply le_bool. }
 assert (F:z-a<>0).
 { intro U. rewrite U,<-plus_n_O in Q. rewrite <-Q in Z.
   exact (Bridge.no_cycle Z). }
 cbn [outputs map interpretation removals cleanInputs NativeEdit.legal]. fold a z.
 rewrite M,N,P,Q. auto 8.
Qed.

Lemma ordered v n bs emit :
 makePlan v n true false=Some bs ->
 chain n 0 (outputs emit bs) /\ bs<>[].
Proof.
 intro P. destruct (plan_provenance _ _ _ _ _ P) as [_ [_ [_ [[s [S [U J]]] _]]]].
 split.
 - pose proof (order_from_stack _ emit _ S []) as F.
   assert (nilapp:forall l:list Owner,l++[]=l) by (induction l;cbn;congruence).
   rewrite nilapp,<-U in F. apply F. destruct s;[contradiction|exact (proj1 (proj2 (proj2 S)))].
 - destruct s as [|h t];[contradiction|].
   assert (M:member h bs) by (rewrite U;apply (proj2 (reversed_members h (h::t)));now left).
   intro E. rewrite E in M. exact M.
Qed.

Theorem deliver limit capacity cap repair r ticket d v rich emit bs :
 makePlan v (length (content d)) true false=Some bs ->
 let p:=interpretation (content d) 0 (outputs emit bs) in
 soundRoot d -> hasLegacyFooter (content d)=false ->
 unchanged ticket (atStart r) -> unchanged ticket (atSwap r) ->
 length (after p)<=limit -> length (content d)<=capacity -> peak (pack p)<=capacity ->
 (forall b,member b bs -> encodableAt (content d) emit b) ->
 writePlan limit capacity cap repair r ticket d v true false false false true rich emit=
 replaceRoot cap ticket (whole (after p) rich (endingBasis d)).
Proof.
 intros P p D N X Y H A B K.
 destruct (ordered _ _ _ emit P) as [O NE].
 destruct (coordinates _ _ _ _ O K) as [R [C L]].
 destruct (freeze_fits (content d) limit _ 0 0 O H) as [ds [rs [n F]]].
 pose proof (proj1 (EditedBlocks.local_write _ _ _ _ _ _ _ _ _ F)) as E.
 fold p in E,L. rewrite <-E in L at 1.
 destruct (raw_obligations capacity p R L C B) as [Q [U [W [S [G [M I]]]]]].
 assert (Has:1<=length (instructions 0 0 (pack p))).
 { unfold p. destruct bs;[contradiction|apply packed_changes]. }
 exact (staged_partition limit capacity cap repair r ticket d v true false rich emit bs ds rs n (pack p)
    P F Q U W D N X Y (eq_ind _ (fun s=>NativeEdit.legal s 0 p) L _ E) Has S G A
    (eq_ind _ (fun s=>length s<=capacity) M _ U) I).
Qed.
Print Assumptions coordinates.
Print Assumptions deliver.

(* Locate by the ordered owner walk even when every emitted value is
   identical. No search on the rendered text or on the new wire. *)
Fixpoint prefixWire old x (emit:Export) (bs:list Owner) : Text :=
 match bs with
 | []=>[]
 | b::rest=>selected old x (fst (extent b)-x)++emit b++
             prefixWire old (snd (extent b)) emit rest
 end.
Fixpoint endAt x (bs:list Owner) :=
 match bs with []=>x | b::rest=>endAt (snd (extent b)) rest end.
Definition preceding old x emit bs b :=
 prefixWire old x emit bs++selected old (endAt x bs) (fst (extent b)-endAt x bs).
Lemma destination old emit prefix b suffix : forall x,
 after (interpretation old x (outputs emit (prefix++b::suffix)))=
 preceding old x emit prefix b++emit b++
 after (interpretation old (snd (extent b)) (outputs emit suffix)).
Proof.
 induction prefix as [|h t IH];intro x;[reflexivity|].
 cbn [app outputs map interpretation after preceding prefixWire endAt].
 unfold outputs in IH. rewrite IH. unfold preceding. now rewrite <-!app_assoc.
Qed.
Lemma member_at b (bs:list Owner) : member b bs -> exists l r,bs=l++b::r.
Proof.
 induction bs as [|x t IH];[contradiction|]. intros [->|M].
 - exists [],t. reflexivity.
 - destruct (IH M) as [l [r ->]]. exists (x::l),r. reflexivity.
Qed.

Definition emittedAt (old next:Text) bs emit b :=
 exists l r, bs=l++b::r /\
 selected next (length (preceding old 0 emit l b)) (length (emit b))=emit b.

Definition effect pure sample old next v bs emit :=
 (forall b,member b bs ->
    origin v (retained v) 0 0 b /\ faithful pure (sample b) (emit b) /\
    emittedAt old next bs emit b) /\
 (forall a z p q,isGap v (retained v) 0 0 a z p q -> a<z \/ p<q ->
    exists b,member b bs /\ matches b a z p q /\
      faithful pure (sample b) (emit b) /\ emittedAt old next bs emit b) /\
 (forall i,i<length old -> protectedUnit v i ->
    exists j,relocate (interpretation old 0 (outputs emit bs)) i=Some j /\
             j<length next /\ get next j=get old i).

(* This theorem pairs the exact committed spelling with each observation.
   It only uses the given observations, without asserting that a future
   parse in a different reference context repeats those observations. *)
Theorem checked_publication limit capacity cap repair r ticket d v rich bs
                            pure sample offer :
 let old:=content d in let emit:=payload offer in
 let p:=interpretation old 0 (outputs emit bs) in
 makePlan v (length old) true false=Some bs ->
 sound pure sample offer -> allOffered offer bs=true ->
 soundRoot d -> hasLegacyFooter old=false ->
 unchanged ticket (atStart r) -> unchanged ticket (atSwap r) ->
 length (after p)<=limit -> length old<=capacity -> peak (pack p)<=capacity ->
 (forall b,member b bs -> encodableAt old emit b) ->
 let next:=whole (after p) rich (endingBasis d) in
 writePlan limit capacity cap repair r ticket d v true false false false true rich emit=
 replaceRoot cap ticket next /\ soundRoot next /\
 effect pure sample old (content next) v bs emit.
Proof.
 intros old emit p P S All D N X Y H A B K next.
 pose proof (deliver limit capacity cap repair r ticket d v rich emit bs P D N X Y H A B K) as F.
 split;[exact F|]. split;[reflexivity|].
 pose proof (proj2 (proj2 (proj2 (proj2 (plan_provenance _ _ _ _ _ P))))) as Orig.
 assert (Each:forall b,member b bs -> faithful pure (sample b) (emit b) /\
                       emittedAt old (content next) bs emit b).
 { intros b M. split.
   - apply S. exact (proj1 (all_offered _ _) All b M).
   - destruct (member_at b bs M) as [l [u E]]. exists l,u. split;[exact E|].
     change (selected (after p) (length (preceding old 0 emit l b)) (length (emit b))=emit b). unfold p. rewrite E,destination. apply copy_exact. }
 split;[intros b M;auto|]. split.
 - intros a z y q G T. destruct (covers_all _ _ _ _ _ _ _ _ _ P G T) as [b [M W]].
   exists b. auto.
 - destruct (publication limit capacity cap repair r ticket d v true false false false true rich emit
     (Some (storeAt (bump cap ticket) next)) D N F) as [plan [J Evidence]].
   fold old in J. rewrite P in J. injection J as <-.
   exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Evidence)))))).
Qed.
Print Assumptions checked_publication.
