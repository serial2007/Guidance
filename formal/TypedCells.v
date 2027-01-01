(* Instantiate a rectangular receipt with the full formatted tape. A Qt
   header and a U+FFFC object need not have distinct raw spellings. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor Native NativeEdit Rank Balance
 Bridge Selection Damage Restriction Reload IndexedRows ScopeBoundaries CellCutsProgram
 CellSelection CellClearing SeriesProgram MergedRanges StepReceipts CellIdentity FragmentState.
Require InlineScope FormulaReceipts.

Fixpoint indices {A:Type} (xs:list A) (i:nat):Text:=
 match xs with []=>[]|_::t=>i::indices t (S i) end.
Lemma many {A:Type} (xs:list A) :forall i,length (indices xs i)=length xs.
Proof. induction xs;intros i;[reflexivity|]. cbn [indices length]. now rewrite IHxs. Qed.
Definition nth {A:Type} (fallback:A) (xs:list A) (i:nat):=
 match skipn i xs with []=>fallback|x::_=>x end.
Lemma recover {A:Type} (xs:list A) default:
 forall before,map (nth default (before++xs)) (indices xs (length before))=xs.
Proof.
 induction xs as [|h t IH];intros pre;[reflexivity|].
 cbn [indices map]. specialize (IH (pre++[h])).
 rewrite <-app_assoc,length_app in IH. cbn [app length] in IH. rewrite <-plus_n_Sm,<-plus_n_O in IH.
 rewrite IH. unfold nth. clear IH. f_equal. induction pre;[reflexivity|exact IHpre].
Qed.
Section Map.
Context {A:Type} (f:nat->A).
Definition lift:=option_map (map (option_map f)).
Lemma through_marked xs:
 map (option_map f) (map (@Some nat) xs)=map (@Some A) (map f xs).
Proof. induction xs;[reflexivity|]. cbn [map]. now rewrite IHxs. Qed.
Lemma holes_same n:map (option_map f) (holes n)=holes n.
Proof. induction n;[reflexivity|]. cbn [holes map]. now rewrite IHn. Qed.
Lemma cut_map saved a d k n:
 recordCut (lift saved) a d k n=lift (recordCut saved a d k n).
Proof.
 destruct saved as [xs|];[|reflexivity]. unfold lift. cbn [recordCut option_map].
 rewrite map_length. destruct (badReceipt _ _ _ _ _);[reflexivity|].
 cbn [option_map]. now rewrite !InlineScope.map_concat,holes_same,
       FormulaReceipts.prefix_map,FormulaReceipts.suffix_map.
Qed.
Lemma rest_map cuts:forall n saved,recordRest cuts n (lift saved)=lift (recordRest cuts n saved).
Proof.
 induction cuts as [|[[[a d] b] k] t IH];intros n saved;[reflexivity|].
 cbn [recordRest]. now rewrite cut_map,IH.
Qed.
Lemma group_map h t n xs ys:
 recordGroup h t n (Some (map (@Some nat) xs))=Some (map (@Some nat) ys) ->
 recordGroup h t n (Some (map (@Some A) (map f xs)))=Some (map (@Some A) (map f ys)).
Proof.
 destruct h as [[[a d] b] k]. intro H.
 pose proof (f_equal lift H) as E. unfold recordGroup in *.
 rewrite <-rest_map,<-cut_map in E. unfold lift in E. cbn [option_map] in E.
 now rewrite !through_marked in E.
Qed.
Fixpoint remove (cuts:list Cut) (xs:list A):list A:=
 match cuts with
 | []=>xs |(a,b)::t=>let rest:=remove t xs in firstn a rest++skipn (a+(b-a)) rest end.
Lemma erase_map cuts xs:map f (erase cuts xs)=remove cuts (map f xs).
Proof.
 induction cuts as [|[a b] t IH];[reflexivity|].
 cbn [erase remove]. unfold splice. cbn [app].
 rewrite InlineScope.map_concat,<-FormulaReceipts.prefix_map,<-FormulaReceipts.suffix_map. now rewrite IH.
Qed.
End Map.

(* The caller need not assume that observe/recordGroup happened to
   succeed. Derive the receipts of the planned physical deletion. *)
Theorem rectangle {A:Type} (default:A) ready rows cols rect read old (cells:list A):
 length cells=length old ->
 let cuts:=selectedCuts ready rows cols rect read (length old) in
 let live:=erase cuts old in
 (cuts=[] /\ live=old) \/
 exists first tail,observe cuts 0 0 old live=Some (first::tail) /\
   issue (first::tail) old=live /\
   recordGroup (deletion first) (map deletion tail) (length live) (Some (map (@Some A) cells))=
   Some (map (@Some A) (remove (flat_map cutFor (flat_map (visit read) (fieldsIn rect))) cells)).
Proof.
 intros E cuts live. destruct (planned ready rows cols rect read old) as [rs [C O]].
 fold cuts live in C,O. destruct rs as [|first tail].
 - apply accepted_iff in C. left. inversion C. auto.
 - right. exists first,tail. split;[exact C|]. split;[exact O|].
   pose proof (selected_identity ready rows cols rect read old (indices cells 0) first tail C
              ltac:(now rewrite many)) as V.
   pose proof (group_map (nth default cells) _ _ _ _ _ V) as K.
   assert (Z:map (nth default cells) (indices cells 0)=cells) by exact (recover cells default []).
   rewrite erase_map,!Z in K. exact K.
Qed.
(* The leading paragraph header is not editable unit zero. Attribute
   continuation headers to their actual separator on the left. *)
Definition rawUnit (readBreak:Boundary->nat) cell :=
 match cell with Header _ f=>readBreak (boundary f) | Ink g=>character g end.
Theorem full_cell_payload ready rows cols rect read readBreak block :
 let cells:=skipn 1 (tape block) in
 let old:=map (rawUnit readBreak) cells in
 let cuts:=selectedCuts ready rows cols rect read (length old) in
 let live:=erase cuts old in
 (cuts=[] /\ live=old) \/
 exists first tail,observe cuts 0 0 old live=Some (first::tail) /\
   issue (first::tail) old=live /\
   recordGroup (deletion first) (map deletion tail) (length live) (Some (map (@Some Cell) cells))=
   Some (map (@Some Cell) (remove (flat_map cutFor (flat_map (visit read) (fieldsIn rect))) cells)).
Proof.
 intros cells old cuts live.
 exact (rectangle (Ink (glyph 0 0 Plain)) ready rows cols rect read old cells ltac:(unfold old;now rewrite map_length)).
Qed.
Print Assumptions rectangle.
Print Assumptions full_cell_payload.
