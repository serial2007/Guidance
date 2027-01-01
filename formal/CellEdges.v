(* The payload has no column padding until the field has been written.
   Never Unicode-trim a temporary QTextDocument or a partial selection. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor Rank Balance Bridge
 Selection Damage NativeEdit ContainerProgram SourceLex SourceMarkup
 ImageLabelProgram ImageNumber AttributeNumber ParagraphProgram CellFieldProgram.
Require ImageTarget ScopeBoundaries ColumnSequence.

Lemma space_bounds c:white c=true ->0<c /\ c<=12288.
Proof.
 unfold white,horizontal,SourceLex.between. intro H.
 repeat match goal with
 | H:orb _ _=true|-_=>apply split_or in H as [H|H]
 | H:andb _ _=true|-_=>apply split_and in H as [L U]
 end.
 all:try match goal with K:Nat.eqb ?u _=true |- _ =>apply eqb_true in K;subst u;split;apply le_bool;reflexivity end.
 all:match goal with P:Nat.leb _ ?u=true, Q:Nat.leb ?u _=true |- _=>
    apply le_bool in P,Q;split;
   [eapply trans;[|exact P];apply le_bool;reflexivity
   |eapply trans;[exact Q|apply le_bool;reflexivity]] end.
Qed.
Lemma space_digits c:white c=true ->
 exists ds,printDigits 5 c []=Some ds /\
 forall rest,entity (35::ds++59::rest)=Some (S (length ds)+2,[c]).
Proof.
 intro W. destruct (space_bounds _ W) as [L U].
 assert (K:c<limit 5) by (eapply trans;[apply le_n_S;exact U|apply le_bool;reflexivity]).
 destruct (decimal_atom c L K (fits_scalar c L U)) as [ds [D [_ E]]]. exists ds. auto.
Qed.
Theorem protected_payload c :
 (white c=false /\ protected c=[c]) \/
 (white c=true /\ forall refs prior rest,
    nextToken refs prior (protected c++rest)=take (length (protected c)) (TextRun [c])).
Proof.
 unfold protected. destruct (white c) eqn:H;[right;split;[reflexivity|]|now left].
 intros refs prior rest. destruct (space_digits _ H) as [ds [D E]]. unfold edgeEntity. rewrite D.
 cbn [app]. rewrite <-app_assoc.
 change (match entity (35::ds++59::rest) with Some (n,data)=>take n (TextRun data) |None=>text1 38 end=
         take (S (S (length (ds++[59])))) (TextRun [c])).
 rewrite E,length_app. cbn [length]. now rewrite <-!plus_n_Sm,<-!plus_n_O.
Qed.

Lemma edge_shape c:
 (horizontal c=false /\ protected c=[c]) \/
 (exists ds,protected c=38::35::ds++[59]).
Proof.
 unfold protected. destruct (white c) eqn:E.
 - right. destruct (space_digits _ E) as [ds [D _]]. exists ds. unfold edgeEntity. now rewrite D.
 - left. unfold white in E. destruct (horizontal c);[discriminate|auto].
Qed.
Lemma safe_head c tail:
 dropWhile horizontal (protected c++tail)=protected c++tail.
Proof.
 destruct (edge_shape c) as [[H ->]|[ds ->]];[cbn [app dropWhile];now rewrite H|reflexivity].
Qed.
Lemma safe_back c prefix:
 dropWhile horizontal (reverseText (prefix++protected c))=reverseText (prefix++protected c).
Proof.
 rewrite ImageTarget.back_join.
 destruct (edge_shape c) as [[H ->]|[ds ->]].
 - change (dropWhile horizontal (c::reverseText prefix)=c::reverseText prefix).
   cbn [dropWhile]. now rewrite H.
 - change (dropWhile horizontal (reverseText ((38::35::ds)++[59])++reverseText prefix)=
           reverseText ((38::35::ds)++[59])++reverseText prefix).
   rewrite ImageTarget.back_join. reflexivity.
Qed.
Theorem padding_exact s:withoutPadding (finishEdges s)=finishEdges s.
Proof.
 destruct s as [|c t];[reflexivity|]. unfold withoutPadding,GridScanProgram.trimmedField,finishEdges.
 rewrite safe_head. destruct (reverseText t) as [|z r].
 - rewrite ScopeBoundaries.append_nil.
   pose proof (safe_back c []) as E. cbn [app] in E. now rewrite E,ImageTarget.back_twice.
 - rewrite app_assoc,safe_back,ImageTarget.back_twice. reflexivity.
Qed.
Theorem interior a t z :
 finishEdges (a::t++[z])=protected a++t++protected z.
Proof.
 unfold finishEdges. rewrite ImageTarget.back_join.
 change (protected a++(reverseText (reverseText t)++protected z)=protected a++t++protected z).
 now rewrite ImageTarget.back_twice.
Qed.
Theorem slice_never_inherits field listed empty prefix text :
 CellFieldProgram.append field false listed empty prefix text=field++text.
Proof. reflexivity. Qed.
Theorem item_keeps_prefix field prefix text :
 let result:=CellFieldProgram.append field true true false prefix text in
 selected result (length field) (length prefix)=prefix /\
 skipn (length field+length prefix) result=text.
Proof.
 intro result. change (selected (field++prefix++text) (length field) (length prefix)=prefix /\
                         skipn (length field+length prefix) (field++prefix++text)=text).
 split;[apply copy_exact|]. rewrite app_assoc,<-length_app. apply drop_prefix.
Qed.
Theorem empty_item field prefix :
 CellFieldProgram.append field true true true (prefix++[32]) []=field++prefix.
Proof.
 unfold CellFieldProgram.append,runPrefix. rewrite ImageTarget.back_join.
 change (field++reverseText (reverseText prefix)++[]=field++prefix).
 now rewrite ImageTarget.back_twice,ScopeBoundaries.append_nil.
Qed.
Print Assumptions protected_payload.
Print Assumptions padding_exact.
Print Assumptions interior.

Lemma non_task a t : Nat.eqb a 91=false ->Nat.eqb a 45=false ->task (a::t)=false.
Proof.
 intros L M. destruct t as [|b [|c [|d [|e t]]]];try reflexivity;
   cbv [task taskBody leadingBullet];rewrite ?L,?M;reflexivity.
Qed.
Lemma no_tail_task pre z :
 task (pre++protected z)=true ->task (pre++[z])=true.
Proof.
 destruct (edge_shape z) as [[_ ->]|[ds ->]];[tauto|].
 destruct pre as [|a [|b [|c [|d [|e [|f t]]]]]];try reflexivity.
 - cbn [app]. rewrite non_task by reflexivity. discriminate.
 - destruct ds as [|x [|y ds]];cbv [app task leadingBullet taskBody checkedMark];now destruct (Nat.eqb a 91),(Nat.eqb a 45).
 - destruct ds;cbv [app task taskBody];now destruct (leadingBullet a b).
 - cbv [app task taskBody checkedMark]. now destruct (leadingBullet a b),(Nat.eqb c 91).
 - cbv [app task taskBody]. now destruct (leadingBullet a b),(Nat.eqb c 91),(checkedMark d).
 - cbv [app task]. now destruct (leadingBullet a b),(taskBody c d e).
 - auto.
Qed.
Lemma no_edge_task s:task (finishEdges s)=true -> task s=true.
Proof.
 destruct s as [|a t];[tauto|]. unfold finishEdges.
 destruct (edge_shape a) as [[_ ->]|[ds ->]].
 - destruct (reverseText t) as [|z r] eqn:R.
   + pose proof (ImageTarget.back_twice t) as K. rewrite R in K. now rewrite <-K.
   + assert (T:t=reverseText r++[z]).
     { rewrite <-(ImageTarget.back_twice t),R.
       change (reverseText ([z]++r)=reverseText r++[z]). now rewrite ImageTarget.back_join. }
     rewrite T. apply (no_tail_task (a::reverseText r) z).
 - cbn [app]. rewrite non_task by reflexivity. discriminate.
Qed.
Lemma quote_not_task s:task (distinguish false s)=false.
Proof.
 unfold distinguish. cbn [negb andb]. destruct (task s) eqn:H;[|exact H].
 destruct s as [|a [|b [|c [|d [|e t]]]]];try discriminate.
 - reflexivity.
 - cbn [task taskBody]. now destruct (leadingBullet a b).
Qed.
Theorem literal_checkbox s:
 task (withoutPadding (finish false s))=false.
Proof.
 unfold finish. rewrite padding_exact. destruct (task _) eqn:H;[|reflexivity].
 apply no_edge_task in H. rewrite quote_not_task in H. discriminate.
Qed.
Theorem listed_checkbox s:finish true s=finishEdges s.
Proof. reflexivity. Qed.
Print Assumptions literal_checkbox.

(* A real task and its label survive the same decision. Neither the
   padding step nor the literal-label guard may quote its opening. *)
Definition taskPrefix m:=45::32::91::m::93::[32].
Theorem empty_task m : checkedMark m=true ->
 task (withoutPadding (finish true
    (CellFieldProgram.append [] true true true (taskPrefix m) [])))=true.
Proof.
 intro M. rewrite listed_checkbox,padding_exact.
 change (task (45::32::91::m::[93])=true). cbv [task taskBody leadingBullet]. now rewrite M.
Qed.
Theorem task_label m middle z : checkedMark m=true ->
 let value:=CellFieldProgram.append [] true true false (taskPrefix m) (middle++[z]) in
 let field:=withoutPadding (finish true value) in
 task field=true /\ skipn (length (taskPrefix m)) field=middle++protected z.
Proof.
 intros M value field. unfold field. rewrite listed_checkbox,padding_exact.
 change (task (finishEdges (45::(32::91::m::93::32::middle)++[z]))=true /\
    skipn 6 (finishEdges (45::(32::91::m::93::32::middle)++[z]))=middle++protected z).
 rewrite interior. split;[|reflexivity].
 change (task (45::32::91::m::93::32::middle++protected z)=true).
 cbv [task taskBody leadingBullet]. now rewrite M.
Qed.
Print Assumptions task_label.
Print Assumptions empty_task.
