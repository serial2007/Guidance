(* The first cell marker is a live table property. Later paragraph
   separators in the same cell are ordinary, restorable character formats. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor Native NativeEdit
 Selection Rank Balance Restriction RefHistory FragmentState FragmentProgram
 FragmentRange FragmentReplay TableState TableHistoryProgram.

Theorem initial_ownership valid opening position :
 ownsInitial true valid opening position=true <->
 valid=true /\ opening<position.
Proof.
 unfold ownsInitial. split.
 - intro H. apply Damage.andb_iff in H as [V L]. split;[exact V|apply le_bool,L].
 - intros [-> L]. apply le_bool,L.
Qed.
Theorem marker_guard opening : ownsInitial true true opening opening=false.
Proof. unfold ownsInitial. now rewrite never_self. Qed.

Definition rehead p f := paragraphOf (paragraph p) f (letters p).
Lemma restore_marker pre old oldTail live liveTail post a p :
 nativeRestore (pre++live::liveTail++post)
    (saved (length pre) old oldTail (S (length liveTail)) a p) true=
 Some (tape (pre++rehead old (initial live)::oldTail++post)).
Proof.
 unfold nativeRestore,saved. cbn [firstRank consume]. rewrite rank_window.
 cbn [savedCells savedInitial savedParagraph negb].
 rewrite (wire_window pre live),read_prefix,erase_end,(wire_window pre (rehead _ _)).
 unfold middle,rehead. cbn [paragraph letters initial].
 destruct (map Ink (letters old)++tape oldTail);reflexivity.
Qed.
Definition cellBoundary opening (pre:Blocks) :=
 Nat.eqb opening (length (tape pre)).
Definition targetHead opening pre old live :=
 if cellBoundary opening pre then rehead old (initial live) else old.

Theorem restore_in_cell pre old oldTail live liveTail post a p opening :
 opening<=length (tape pre) ->
 restoreCell (pre++live::liveTail++post)
   (saved (length pre) old oldTail (S (length liveTail)) a p) true opening=
 Some (tape (pre++targetHead opening pre old live::oldTail++post)).
Proof.
 intro H. unfold restoreCell,targetHead,cellBoundary. cbn [saved firstRank].
 pose proof (position_suffix pre (live::liveTail++post) 0) as P.
 rewrite <-plus_n_O in P. cbn [blockPosition] in P. rewrite <-plus_n_O in P. rewrite P.
 destruct (Nat.eqb _ _) eqn:E.
 - apply eqb_true in E. rewrite E,marker_guard. apply restore_marker.
 - assert (L:opening<length (tape pre)).
   { destruct H;[rewrite self_equal in E;discriminate|now apply le_n_S]. }
   rewrite (proj2 (initial_ownership _ _ _) (conj eq_refl L)). apply restore_fragment.
Qed.

(* The marker's initial face agrees when the two snapshots belong
   to the same cell and sameCellFormat holds. Interior initial faces
   do not need to agree at all. *)
Definition sameMarker opening pre old live :=
 opening=length (tape pre) -> initial old=initial live.
Lemma local_exact pre old oldTail live liveTail post a p opening :
 opening<=length (tape pre) -> sameMarker opening pre old live ->
 restoreCell (pre++live::liveTail++post)
   (saved (length pre) old oldTail (S (length liveTail)) a p) true opening=
 Some (tape (pre++old::oldTail++post)).
Proof.
 intros L H. rewrite restore_in_cell by assumption.
 unfold targetHead,cellBoundary. destruct (Nat.eqb _ _) eqn:E;[|reflexivity].
 apply eqb_true in E. rewrite <-(H E). now destruct old.
Qed.

Definition exchangeCell doc s opening a p :=
 match nativeInverse doc s a p,restoreCell doc s true opening with
 | Some back,Some next=>match decode next with
     | Some bs=>Some (bs,back) | None=>None end
 | _,_=>None end.
Theorem cell_roundtrip pre old oldTail live liveTail post a p x y opening :
 opening<=length (tape pre) -> sameMarker opening pre old live ->
 let before:=pre++old::oldTail++post in
 let after:=pre++live::liveTail++post in
 let command:=saved (length pre) old oldTail (S (length liveTail)) a p in
 let back:=saved (length pre) live liveTail (S (length oldTail)) x y in
 exchangeCell after command opening x y=Some (before,back) /\
 exchangeCell before back opening a p=Some (after,command).
Proof.
 intros L E. cbv zeta. unfold exchangeCell.
 assert (F:sameMarker opening pre live old) by (intro H;symmetry;apply E,H).
 split;rewrite inverse_fragment,local_exact,decode_exact;auto.
Qed.

(* Negative control: under the former blanket table exclusion, a
   different initial format really is lost, even with identical text. *)
Theorem all_table_heads_is_wrong pre old live post a p :
 initial old<>initial live ->
 nativeRestore (pre++live::post) (saved (length pre) old [] 1 a p) true<>
 Some (tape (pre++old::post)).
Proof.
 intros N K. pose proof (restore_marker pre old [] live [] post a p) as R. cbn [app length] in R. rewrite R in K.
 injection K as Q. apply no_format_collapse in Q.
 apply (f_equal (skipn (length pre))) in Q. cbn [app] in Q.
 rewrite !read_after in Q. injection Q as Q. apply N.
 destruct old;cbn [rehead] in Q. now injection Q.
Qed.
Print Assumptions cell_roundtrip.
Print Assumptions all_table_heads_is_wrong.
