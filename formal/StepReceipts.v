(* Relate the two loops in UndoHistory::record to the actual UTF-16
   coordinate of each accepted rectangular or IME receipt. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Damage Selection ScopeBoundaries Restriction IndexedRows Reload CellCutsProgram
 CellSelection CellClearing SeriesProgram MergedRanges IMEProgram InputMethod.

Definition deletion (r:Cut):Receipt:=(fst r,snd r,fst r,0).
Fixpoint total (rs:list Cut):=match rs with []=>0 | (_,n)::t=>n+total t end.
Lemma rewind_cells rs : forall n,rewindLengths (map deletion rs) n=n+total rs.
Proof.
 induction rs as [|[a w] t IH];intro n;cbn [rewindLengths map deletion fst snd total].
 - now rewrite <-plus_n_O.
 - rewrite IH,assoc. now destruct (n+w).
Qed.
Lemma deleted_count x y cs old new rs : Matches x y cs old new rs ->
 length old=length new+total rs.
Proof.
 intro M. induction M;cbn [total];[now rewrite <-plus_n_O|].
 rewrite !length_app,IHM,<-!assoc. now rewrite (assoc (length removed)),(comm (length removed)),<-assoc.
Qed.
Lemma forward_cells x y cs old new rs :
 Matches x y cs old new rs ->
 forall prefix suffix labels, length prefix=y ->
 denotes labels (prefix++old++suffix) ->
 exists result,recordRest (map deletion rs) (length (prefix++old++suffix)) (Some labels)=Some result /\
 denotes result (prefix++new++suffix).
Proof.
 intro M. induction M;intros prefix suffix labels L D;[exists labels;auto|]. subst y.
 cbn [map recordRest deletion fst snd].
 rewrite <-!app_assoc,!(app_assoc prefix same) in D|-*.
 set (front:=prefix++same) in *. rewrite <-length_app,<-plus_n_O.
 rewrite !length_app,cancel_middle,<-length_app.
 destruct (record_exact labels front removed [] (old++suffix) D) as [kept [C K]].
 cbn [app length] in C,K. rewrite <-!length_app. fold front. rewrite <-app_assoc,(app_assoc prefix same). fold front. rewrite C. eapply IHM;[apply length_app|exact K].
Qed.
Theorem group_cells cs x y old new first rest prefix suffix labels :
 Matches x y cs old new (first::rest) -> length prefix=y ->
 denotes labels (prefix++old++suffix) ->
 exists result,recordGroup (deletion first) (map deletion rest)
    (length (prefix++new++suffix)) (Some labels)=Some result /\
 denotes result (prefix++new++suffix).
Proof.
 destruct first as [j d]. intros M L D.
 pose proof (forward_cells _ _ _ _ _ _ M prefix suffix labels L D) as R.
 pose proof (deleted_count _ _ _ _ _ _ M) as E.
 cbn [recordGroup map deletion recordRest total fst snd] in *.
 rewrite rewind_cells. rewrite !length_app,E,<-plus_n_O in R.
 rewrite !length_app. rewrite <-!assoc in R. rewrite <-!assoc.
 rewrite (assoc d),(comm d),<-assoc in R.
 rewrite (comm (length suffix) (total rest)).
 rewrite (comm d (length suffix)),!assoc,cancel_end in R. rewrite !assoc.
 exact R.
Qed.

Theorem pending_not_spent a b :
 consumedSplit a b true true=false /\ consumedSplit a false true false=false.
Proof. now destruct a,b. Qed.
Theorem two_receipts p v :
 splitReceipt p (endCut p-firstCut p) (InputMethod.kept p+length (v:Text))=
 ((start p,deleted p,if Nat.ltb (start p) (target p) then start p else start p-erased p+length v,0),
  (target p,erased p,target p,length v)).
Proof. unfold splitReceipt,InputMethod.kept. now rewrite sub_plus. Qed.
Lemma split_width left drop right extra put :
 length (left++put++right:Text)+length (drop:Text)-length put=
 length (left++drop++right) /\
 length (left++drop++right)+length put-length drop=length (left++put++right) /\
 rewindLengths [(length left,length drop,extra,length put)] (length (left++put++right))=
 length (left++drop++right).
Proof.
 cbn [rewindLengths]. rewrite !length_app,!assoc.
 assert (H:forall l a b r,l+a+r+b-a=l+b+r).
 { intros. rewrite <-!assoc,cancel_middle. now rewrite (comm r b). }
 repeat split;apply H.
Qed.

Theorem preserved_middle p a b c d e removal v labels :
 start p=length a -> deleted p=length removal ->
 target p=length c -> erased p=length d -> a++b=c++d++e ->
 denotes labels (a++removal++b) ->
 let '(first,second):=splitReceipt p (endCut p-firstCut p) (InputMethod.kept p+length (v:Text)) in
 exists final,recordGroup first [second] (length (c++v++e)) (Some labels)=Some final /\
 denotes final (c++v++e) /\ replaceBoth (a++removal++b) p v=c++v++e.
Proof.
 intros A D T K B H. rewrite two_receipts,A,D,T,K. cbn [recordGroup recordRest].
 destruct (split_width c d e (length c) v) as [_ [Advance Rewind]].
 rewrite Rewind,Advance,<-B.
 destruct (record_exact labels a removal [] b H) as [mid [L F]].
 cbn [app length] in L,F. rewrite L,B in *.
 destruct (record_exact mid c d v e F) as [result [J Y]].
 exists result. split;[exact J|]. split;[exact Y|].
 unfold replaceBoth. rewrite A,D,T,K,write_exact. cbn [app]. now rewrite B,write_exact.
Qed.
Theorem disjoint_left pre removed middle chosen post v labels :
 let p:=plan (length (pre++removed++middle)) (length chosen) (length pre) (length removed) in
 0<length middle -> denotes labels (pre++removed++middle++chosen++post) ->
 let '(first,second):=splitReceipt p (endCut p-firstCut p) (InputMethod.kept p+length (v:Text)) in
 exists final,recordGroup first [second] (length (pre++v++middle++post)) (Some labels)=Some final /\
 denotes final (pre++v++middle++post) /\
 first=(length (pre++removed++middle),length chosen,length (pre++v++middle),0).
Proof.
 intros p M D.
 rewrite (app_assoc removed middle),(app_assoc pre (removed++middle)) in D.
 pose proof (preserved_middle p (pre++removed++middle) post pre removed (middle++post) chosen v labels
    eq_refl eq_refl eq_refl eq_refl ltac:(now rewrite <-!app_assoc) D) as H.
 rewrite two_receipts in H|-*. destruct H as [f [L [R _]]]. exists f. split;[exact L|]. split;[exact R|].
 unfold p. cbn [start target erased deleted]. rewrite !length_app,not_beyond_start,cancel_middle.
 now rewrite <-assoc,(comm (length middle)).
Qed.
Theorem disjoint_right pre chosen middle removed post v labels :
 let p:=plan (length pre) (length chosen) (length (pre++middle)) (length removed) in
 0<length middle -> denotes labels (pre++chosen++middle++removed++post) ->
 let '(first,second):=splitReceipt p (endCut p-firstCut p) (InputMethod.kept p+length (v:Text)) in
 exists final,recordGroup first [second] (length (pre++middle++v++post)) (Some labels)=Some final /\
 denotes final (pre++middle++v++post) /\
 first=(length pre,length chosen,length pre,0).
Proof.
 intros p M D. pose proof (preserved_middle p pre (middle++removed++post) (pre++middle) removed post
   chosen v labels eq_refl eq_refl eq_refl eq_refl (app_assoc _ _ _) D) as H.
 rewrite two_receipts in H|-*. destruct H as [f [L [R _]]]. rewrite <-app_assoc in L,R.
 exists f. split;[exact L|]. split;[exact R|].
 unfold p. cbn [start target deleted]. rewrite length_app.
 destruct (length middle);[inversion M|]. rewrite <-plus_n_Sm.
 change (Nat.ltb (length pre) (S (length pre+n))) with (Nat.leb (length pre) (length pre+n)).
 now rewrite le_plus.
Qed.
Print Assumptions group_cells.
Print Assumptions pending_not_spent.
Print Assumptions disjoint_left.
Print Assumptions disjoint_right.
