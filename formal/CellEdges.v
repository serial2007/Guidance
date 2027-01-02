(* The payload has no column padding until the field has been written.
   Never Unicode-trim a temporary QTextDocument or a partial selection. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor Rank Balance Bridge
 Selection Damage NativeEdit ContainerProgram SourceLex SourceMarkup
 ImageLabelProgram ImageNumber AttributeNumber ParagraphProgram CellFieldProgram.
Require ImageTarget ScopeBoundaries.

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

Lemma non_task a t : Nat.eqb a 91=false ->Nat.eqb a 45=false ->task (a::t)=false.
Proof.
 intros L M. destruct t as [|b [|c [|d [|e t]]]];try reflexivity;
   cbv [task taskBody leadingBullet];rewrite ?L,?M;reflexivity.
Qed.

(* A real task and its label survive the same decision. Neither the
   padding step nor the literal-label guard may quote its opening. *)
Definition taskPrefix m:=45::32::91::m::93::[32].
