(* A list style belongs to its logical group. It may include start,
   numbering, indentation and any other QTextListFormat property.
   Reconstruct the format map from first occurrences, not label text. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender NativeEdit RefHistoryProgram RefHistory ListHistory
 SeriesProgram SparseReplay SeriesProjection.
Import LocalLists.
Set Implicit Arguments.

Definition sameOwner k r :=
 match groupKey r with
 | Some j=>andb (Nat.eqb j k) (safeItem r)
 | None=>false end.
Fixpoint uniform k rows :=
 match rows with []=>true|r::more=>andb (sameOwner k r) (uniform k more) end.
Lemma host_rows k xs :
 uniform k xs=true <->
 forall r,member r xs -> groupKey r=Some k /\ safeItem r=true.
Proof.
 induction xs as [|x xs IH];[cbn;tauto|].
 cbn [uniform member]. unfold sameOwner at 1.
 split.
 - intro H. apply Damage.andb_iff in H as [A U]. pose proof (proj1 IH U) as T.
   intros r [->|M];[|apply T,M]. destruct (groupKey x) eqn:E;[|discriminate].
   apply Damage.andb_iff in A as [Q S]. apply eqb_true in Q. now subst.
 - intro H. destruct (H x (or_introl eq_refl)) as [G E].
   rewrite G,E,self_equal. cbn. apply (proj2 IH);auto.
Qed.
Definition borrow k (xs:list Item) := map (fun x=>assign x (Some k)) xs.
Lemma surviving_group k xs : uniform k xs=true -> borrow k xs=xs.
Proof.
 induction xs as [|x xs IH];[reflexivity|].
 cbn [uniform]. intro H. apply Damage.andb_iff in H as [C U].
 unfold borrow in *. cbn [map]. rewrite IH by assumption.
 unfold sameOwner in C. destruct (groupKey x) eqn:G;[|discriminate].
 apply Damage.andb_iff in C as [E _]. apply eqb_true in E. subst.
 destruct x;cbn in G. now subst.
Qed.

(* closedRun and extent return facts about different scopes. A complete
   run needs no surviving group. A partial run needs a single live host. *)
Definition host xs := match xs with []=>None | x::_=>groupKey x end.
Definition permitItems closed pre rows post :=
 let owner:=host rows in
 ownership true closed (complete pre rows post)
     (match owner with Some _=>true|_=>false end)
     (match owner with Some k=>uniform k rows | _=>false end).
Definition rebuild closed rows live :=
 if (closed:bool) then recover rows else
 match host live with Some k=>borrow k rows|None=>rows end.
Theorem restored_members closed pre rows post other live suffix :
 permitItems closed pre rows post=true ->
 permitItems closed other live suffix=true ->
 (closed=false -> host rows=host live) ->
 rebuild closed rows live=rows /\ rebuild closed live rows=live.
Proof.
 destruct closed;[intros;split;apply exact_groups|].
 unfold permitItems,rebuild,ownership. cbv zeta.
 intros A B H. rewrite (H eq_refl) in A|-*. destruct (host live);[|discriminate].
 split;apply surviving_group;assumption.
Qed.
Theorem cannot_steal k x pre rows post :
 member x rows -> groupKey x=Some k ->
 (has k (keys pre)=true \/ has k (keys post)=true) ->
 permitItems true pre rows post=false.
Proof. intros X Y Z. apply (@outside_members pre post rows x k X Y Z). Qed.

Definition listStyles (styles:nat->Text) names := map styles names.
Fixpoint styleAt index (names:list Text) :=
 match names with []=>None|x::rest=>
 if Nat.eqb index (length rest) then Some x else styleAt index rest end.
Lemma style_binding styles names n :
 styleAt n (listStyles styles names)=option_map styles (decode n names).
Proof.
 unfold listStyles. induction names as [|x xs IH];[reflexivity|].
 cbn [map styleAt decode]. assert (E:length (map styles xs)=length xs).
 { clear IH. induction xs;cbn;congruence. }
 rewrite E. destruct (Nat.eqb _ _);[reflexivity|exact IH].
Qed.
Theorem retain_styles k index names extra styles :
 lookup k names=Some index ->
 styleAt index (listStyles styles (extra++names))=Some (styles k).
Proof. intro L. now rewrite style_binding,(@decode_older k names extra index L). Qed.

(* The owner choice is made from the document, even for a single
   paragraph, with no assumption about its future block kind. *)
Theorem projection_owner pre old post count :
 localOwner (pre++old++post) (group (length pre) (length old) count)=true <->
 old<>[] /\ bounded pre post old.
Proof.
 unfold localOwner,sealProjection,selectSpan. cbn [left beforeCount andb].
 rewrite read_prefix,read_after,read_prefix,<-length_app,(app_assoc pre old post),read_after.
 apply no_partial_lists.
Qed.

(* Every admitted captured complete span retains its actual runs and
   aliases in a sparse command of arbitrary length, including empty rows. *)
Definition unfoldLists (s:Span Item) :=
 span (rank s) (recover (prior s)) (replacing s).
Theorem sparse_payloads doc groups :
 map unfoldLists (storeAll doc groups)=storeAll doc groups.
Proof.
 unfold storeAll. induction groups as [|g gs IH];[reflexivity|].
 cbn [map]. rewrite IH. unfold unfoldLists. rewrite exact_groups. reflexivity.
Qed.
Print Assumptions restored_members.
Print Assumptions retain_styles.
Print Assumptions projection_owner.
Print Assumptions sparse_payloads.
