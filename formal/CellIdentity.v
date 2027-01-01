(* Assign an arbitrary occurrence label to each Qt position, independently
   of its value. The same observed cuts must work for every labelling. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor Native NativeEdit Rank Balance
 Bridge Selection Damage Restriction Reload IndexedRows ScopeBoundaries CellCutsProgram
 CellSelection CellClearing SeriesProgram MergedRanges StepReceipts.
Require InlineScope FormulaReceipts.

Lemma split_count n (s:Text): n<=length s ->
 exists left right,s=left++right /\ length left=n.
Proof.
 intro B. exists (firstn n s),(skipn n s). split;[symmetry;apply take_drop|].
 apply keep_length,le_bool,B.
Qed.
Lemma label_again x y cs old new rs:Matches x y cs old new rs ->
 forall (labels:Text),length labels=length old ->
 exists kept,Matches x y cs labels kept rs /\ length kept=length new.
Proof.
 intro M. induction M;intros tags L;[exists tags;split;[constructor|exact L]|].
 rewrite !length_app in L.
 destruct (split_count (length same) tags ltac:(rewrite L;apply plus_left)) as [l [rest [-> K]]].
 rewrite length_app,K in L.
 assert (R:length rest=length removed+length old).
 { revert L. generalize (length same). intro n. induction n;[auto|]. intro E. apply IHn. now injection E. }
 destruct (split_count (length removed) rest ltac:(rewrite R;apply plus_left)) as [d [t [-> D]]].
 rewrite length_app,D in R.
 assert (T:length t=length old).
 { revert R. generalize (length removed). intro n. induction n;[auto|]. intro E. apply IHn. now injection E. }
 destruct (IHM t T) as [after [N E]]. exists (l++after). split.
 - rewrite <-K,<-D in N|-*. constructor;[now rewrite D|exact N].
 - now rewrite !length_app,K,E.
Qed.

(* A successful pure-deletion trace never paints a blank origin into
   an equal-looking but different untouched slot. *)
Lemma just_drop (doc:Text) j n size result:
 recordCut (Some (map (@Some nat) doc)) j n 0 size=Some result ->
 result=map (@Some nat) (splice doc j n []).
Proof.
 unfold recordCut,splice. destruct (badReceipt _ _ _ _ _);[discriminate|].
 intro H. injection H as H. subst. cbn [holes app].
 rewrite InlineScope.map_concat,FormulaReceipts.prefix_map,FormulaReceipts.suffix_map. reflexivity.
Qed.
Lemma remaining_sources rs:forall labels result size,
 recordRest (map deletion rs) size (Some (map (@Some nat) labels))=Some result ->
 result=map (@Some nat) (issue rs labels).
Proof.
 induction rs as [|[p n] rs IH];intros labels result size.
 - cbn [map recordRest issue]. intro E. now injection E.
 - cbn [map deletion fst snd recordRest issue].
   destruct (recordCut _ _ _ _ _) as [kept|] eqn:K.
   + apply just_drop in K. subst kept. apply IH.
   + assert (H:forall xs total,@recordRest nat xs total None=None).
     { induction xs as [|[[[a b] c] d] t H];intro m;[reflexivity|apply H]. }
     rewrite H. discriminate.
Qed.
Lemma recorded first rest total labels result:
 recordGroup (deletion first) (map deletion rest) total (Some (map (@Some nat) labels))=Some result ->
 result=map (@Some nat) (issue (first::rest) labels).
Proof.
 destruct first as [p n]. cbn [deletion fst snd recordGroup issue].
 unfold recordGroup. destruct (recordCut _ _ _ _ _) as [kept|] eqn:K.
 - apply just_drop in K. subst kept. apply remaining_sources.
 - assert (H:forall xs size,@recordRest nat xs size None=None).
   { induction xs as [|[[[a b] c] d] t H];intro m;[reflexivity|apply H]. }
   rewrite H. discriminate.
Qed.
Theorem same_occurrences cs old new first tail labels:
 observe cs 0 0 old new=Some (first::tail) -> length labels=length old ->
 recordGroup (deletion first) (map deletion tail) (length new) (Some (map (@Some nat) labels))=
 Some (map (@Some nat) (erase cs labels)).
Proof.
 intros E L. apply accepted_iff in E.
 destruct (label_again _ _ _ _ _ _ E labels L) as [kept [N K]].
 pose proof (physical _ _ _ _ _ _ N [] [] eq_refl) as P.
 pose proof (logical _ _ _ _ _ _ N [] [] eq_refl) as F.
 destruct (group_cells _ _ _ _ _ _ _ [] [] _ N eq_refl (original _)) as [result [R _]].
 cbn [app] in P,F,R. rewrite !append_nil in P,F,R. rewrite K in R. rewrite R.
 apply recorded in R. now rewrite R,F,P.
Qed.
Theorem selected_identity ready rows cols rect read old labels first tail :
 let cs:=selectedCuts ready rows cols rect read (length old) in
 observe cs 0 0 old (erase cs old)=Some (first::tail) -> length labels=length old ->
 recordGroup (deletion first) (map deletion tail) (length (erase cs old)) (Some (map (@Some nat) labels))=
 Some (map (@Some nat) (erase (flat_map cutFor (flat_map (visit read) (fieldsIn rect))) labels)).
Proof.
 intros cs E L. rewrite (same_occurrences _ _ _ _ _ _ E L).
 unfold cs. destruct (selectedCuts _ _ _ _ _ _) as [|h t] eqn:C.
 - cbn [cs observe erase] in E. destruct (sameText old old);discriminate.
 - apply accepted in C as [_ [_ [_ ->]]]. reflexivity.
Qed.
Print Assumptions selected_identity.
