(* An actual input family with no plan, stage, grant or target hypothesis.
   The preserved prefix / suffix can be empty, contain identical paragraphs
   or include invisible definitions. Their *occurrences* are fixed. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Native NativeEdit Operations Rendering StringEditor
 Selection Restriction Rank Balance Damage Origins IndexedRows Pieces Reload
 Lifetime Outside KeptRuns SourceCall SourceCallProgram WriteState WriteExec
 WriteCommit BlockWriteProgram EditedProgram EditedBlocks BlockCommit
 ReceiptProgram ReceiptSelection ReceiptPublication ReceiptProgress.

Definition neighbors a z q n : list (Retained*bool) :=
 (if Nat.eqb a 0 then [] else [(run 0 0 a,false)]) ++
 (if Nat.eqb n 0 then [] else [(run z q n,false)]).

Lemma no_gap v size stack a p : addGap v size stack a a p p=Some stack.
Proof. unfold addGap,descending,edited. now rewrite !never_self. Qed.

Lemma one_gap v size a z q n :
 retained v=neighbors a z q n -> length (baseline v)=z+n ->
 covered v=q+n -> covered v=length (visible v) ->
 forall b,addGap v size [] a z a q=Some [b] ->
 makePlan v size true false=Some [b].
Proof.
 intros R Old New Len b H.
 unfold makePlan,disabled. rewrite Len,self_equal. cbn [negb orb].
 assert (T:collect v size (if Nat.eqb n 0 then [] else [(run z q n,false)]) a a []=Some [b]).
 { destruct n as [|n].
   - cbn [Nat.eqb collect]. rewrite Old,New,<-!plus_n_O. exact H.
   - cbn [Nat.eqb collect original destination width]. rewrite H,Old,New. apply no_gap. }
 rewrite R. unfold neighbors. destruct a as [|a].
 - cbn [Nat.eqb app]. now rewrite T.
 - cbn [Nat.eqb app collect original destination width Nat.add].
   rewrite no_gap. now rewrite T.
Qed.

Definition tableOwner line a z q := owner (rawLine line) a z a q true.
Lemma insert_grid v size line a z q :
 replacesLine v a z a q line -> a<=q ->
 fst (rawLine line)<snd (rawLine line) -> snd (rawLine line)<=size ->
 addGap v size [] a z a q=Some [tableOwner line a z q].
Proof.
 intros R L B C.
 assert (K:replacement v a z a q=Some (tableOwner line a z q)).
 { apply replacement_iff. exists line. auto. }
 destruct R as [A _].
 assert (J:a<=z) by exact (trans (le_S _ _ (le_n _)) A).
 assert (T:Nat.ltb a z=true) by (apply le_bool,A).
 assert (Y:Nat.ltb (fst (rawLine line)) (snd (rawLine line))=true) by (apply le_bool,B).
 apply le_bool in J,L,C.
 unfold addGap,descending,edited,selectOwner.
 rewrite (less_false _ _ J),(less_false _ _ L),T,K.
 cbn [orb andb negb coveredByLast]. unfold covers,inside,BlockWriteProgram.ordered,tableOwner.
 cbn [oldStart oldEnd newStart newEnd highWater extent].
 now rewrite !leb_refl,J,L,Y,C.
Qed.

Lemma projected_body (l old r:Text) line a z q emit :
 rawLine line=(length l,length l+length old) ->
 let b:=tableOwner line a z q in
 interpretation (l++old++r) 0 (outputs emit [b])=
 Change l old (emit b) (Tail r).
Proof.
 intros R b. cbn [outputs map interpretation].
 assert (E:extent b=(length l,length l+length old)) by exact R.
 rewrite E. cbn [fst snd]. rewrite sub_plus,copy_exact.
 unfold selected. cbn [skipn]. replace (length l-0) with (length l) by (destruct (length l);reflexivity).
 now rewrite keep_prefix,<-length_app,app_assoc,drop_prefix.
Qed.

Theorem replace_with_frames limit capacity cap repair readings ticket d v rich emit line a z q n l old r :
 retained v=neighbors a z q n ->
 length (baseline v)=z+n -> covered v=q+n -> covered v=length (visible v) ->
 replacesLine v a z a q line -> a<=q ->
 content d=l++old++r -> rawLine line=(length l,length l+length old) ->
 length old<>0 -> soundRoot d -> hasLegacyFooter (content d)=false ->
 unchanged ticket (atStart readings) -> unchanged ticket (atSwap readings) ->
 length (content d)<=capacity ->
 let value:=emit (tableOwner line a z q) in
 length (l++value++r)<=limit -> storeReady capacity l old value r ->
 writePlan limit capacity cap repair readings ticket d v true false false false true rich emit=
 replaceRoot cap ticket (whole (l++value++r) rich (endingBasis d)).
Proof.
 intros R O N F H A D Raw Positive Sound NoFooter Start Swap Cap value Fits Ready.
 assert (B:fst (rawLine line)<snd (rawLine line)).
 { rewrite Raw. cbn [fst snd]. destruct old as [|u rest];[contradiction|].
   cbn [length]. unfold lt. rewrite <-plus_n_Sm. apply le_n_S,plus_left. }
 assert (C:snd (rawLine line)<=length (content d)).
 { rewrite Raw,D,!length_app,assoc. apply plus_left. }
 pose proof (one_gap v _ _ _ _ _ R O N F _ (insert_grid v _ _ _ _ _ H A B C)) as P.
 pose proof (admitted_edit limit capacity cap repair readings ticket d v rich emit _ P Sound NoFooter Start Swap) as T.
 rewrite D,(projected_body _ _ _ _ _ _ _ _ Raw) in T.
 destruct Ready as [Size [L [U Scalar]]]. rewrite D in Cap.
 apply T;cbn [NativeEdit.legal before after separated privateReady Nat.add app];unfold storeReady;auto 8.
Qed.
Print Assumptions replace_with_frames.
