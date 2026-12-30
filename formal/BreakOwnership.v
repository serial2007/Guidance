(* Erase can only name a real paragraph separator. The Qt end sentinel
   may compare equal to that separator but has index size. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender NativeEdit Balance BreakProgram GridHistory.

Definition validCut (size:nat) (sep:nat->bool) action :=
 match action with
 | Erase i j => i<size /\ sep i=true /\ j=S i
 | _ => True end.
Lemma single_boundary size sep pos beforeFrame guarded :
 validCut size sep (cutBlank size pos (sep pos) beforeFrame guarded).
Proof.
 unfold cutBlank. destruct (Nat.leb size pos) eqn:L, (sep pos) eqn:P;
 cbn;try (destruct (orb beforeFrame guarded);exact I).
 apply outside_bound in L. split;[assumption|]. split;[assumption|].
 clear L P. induction pos;cbn;congruence.
Qed.
Theorem deletion_safe size left right back atStart priorBlank blank guarded afterFrame beforeFrame sep :
 validCut size sep
  (dispatchBlank size left right back atStart priorBlank blank guarded afterFrame beforeFrame sep).
Proof.
 unfold dispatchBlank. destruct (andb _ priorBlank);[apply single_boundary|].
 destruct (andb blank _);[apply single_boundary|].
 destruct (orb _ _);exact I.
Qed.
Theorem terminal_protected size left back beforeFrame sep :
 dispatchBlank size left size back true false true true true beforeFrame sep=Hold.
Proof.
 unfold dispatchBlank,cutBlank.
 assert (E:Nat.leb size size=true) by (induction size;auto).
 destruct back,beforeFrame;cbn;now rewrite E.
Qed.
Theorem rule_is_content valid frame : tailFrame true false valid frame=false.
Proof. reflexivity. Qed.
Theorem retains_blank feeds removed cut :
 dropExtra feeds removed=Some cut -> cut=removed /\ 3<=feeds-cut.
Proof.
 unfold dropExtra,Nat.ltb. destruct (Nat.leb _ _) eqn:E;[discriminate|].
 intro H. injection H as H. subst cut. split;[reflexivity|].
 apply outside_bound in E. now apply le_S_n.
Qed.

Lemma break_length n : length (breaks n)=n.
Proof. induction n;cbn;congruence. Qed.
Lemma two_extra n : breaks (S (S n))=breaks n++breaks 2.
Proof. induction n;[reflexivity|]. change (LF::breaks (S (S n))=LF::(breaks n++breaks 2)).
 now rewrite IHn.
Qed.
Lemma canonical marker n (suffix:Text) :
 splice (breaks (S n)++suffix) 0 (S n-2)
    (LF::(marker++breaks (2-S n)))=LF::(marker++LF::LF::suffix).
Proof.
 destruct n as [|n].
 - cbn. now rewrite <-app_assoc.
 - rewrite two_extra,<-app_assoc. change (splice ([]++breaks n++(breaks 2++suffix)) 0 (n-0)
     (LF::(marker++[]))=LF::(marker++LF::LF::suffix)).
   replace (n-0) with (length (breaks n)) by (rewrite break_length;destruct n;reflexivity).
   rewrite (write_exact [] (breaks n) (breaks 2++suffix)). cbn. now rewrite <-app_assoc.
Qed.
Theorem joined_source prefix marker feeds removed cut value suffix :
 0<feeds -> seamCut marker feeds removed=Some (cut,value) ->
 splice (prefix++breaks feeds++suffix) (length prefix) cut value =
 prefix++LF::(marker++LF::LF::suffix).
Proof.
 destruct feeds as [|n];[intro H;inversion H|]. intro L.
 unfold seamCut. destruct (Nat.eqb _ _);[discriminate|].
 destruct (andb _ _);[discriminate|]. intro H. injection H as H K. subst cut value.
 unfold splice. rewrite keep_prefix.
 assert (skip:forall (p s:Text) k,skipn (length p+k) (p++s)=skipn k s).
 { induction p;intros;cbn;auto. }
 rewrite skip. f_equal. exact (canonical marker n suffix).
Qed.

(* The two source grants have an arbitrary untouched interval, including
   any invisible reference definitions. Only legal native edits publish. *)
Theorem split_grants pre gap marker hidden old new post :
 let p:=Change pre gap (LF::(marker++LF::LF::[])) (Change hidden old new (Tail post)) in
 legal (before p) 0 p ->
 submitAll (before p) 0 p (Some (0,[]))=
 Some (pre++LF::(marker++LF::LF::(hidden++new++post))).
Proof.
 intros p H. rewrite (native_all_edits p H). unfold p. cbn. now rewrite <-app_assoc.
Qed.
Print Assumptions deletion_safe.
Print Assumptions terminal_protected.
Print Assumptions joined_source.
Print Assumptions split_grants.

(* Re-enter SourceFormat::transform at the end of a recognized table.
   The first LF terminates its last row. The marker must occupy a
   single, nonempty line. The following Markdown is unconstrained. *)
Fixpoint oneLine (s:Text) :=
 match s with []=>True | u::rest=>Nat.eqb u LF=false /\ oneLine rest end.
Lemma split_marker marker suffix :
 oneLine marker ->
 split (marker++LF::suffix)=rows marker (physical suffix).
Proof.
 induction marker as [|u rest IH];[reflexivity|].
 intros [U R]. change (prepend u (split (rest++LF::suffix))=rows (u::rest) (physical suffix)).
 rewrite IH by assumption. unfold prepend. now rewrite U.
Qed.
Lemma marker_equal marker : Operations.same marker marker=true.
Proof.
 induction marker as [|u rest IH];[reflexivity|].
 assert (E:Nat.eqb u u=true) by (induction u;auto).
 cbn. now rewrite E,IH.
Qed.
Definition reopenFrame source endOfTable marker valid empty next framed :=
 let start:=skipn endOfTable source in
 let following:=tailRows (split start) in
 readJoin (fromRows true marker following) valid empty next framed.
Theorem delete_reopen pre marker feeds removed cut value suffix :
 oneLine marker -> marker<>[] -> 0<feeds ->
 seamCut marker feeds removed=Some (cut,value) ->
 let file:=splice (pre++breaks feeds++suffix) (length pre) cut value in
 reopenFrame file (length pre) marker true true true false=true /\
 reopenFrame file (length pre) marker true true true true=false /\
 reopenFrame file (length pre) marker true true false false=false.
Proof.
 intros M N F E file. unfold reopenFrame,file.
 rewrite (joined_source _ _ _ _ _ _ _ F E),drop_prefix.
 change (tailRows (split (LF::(marker++LF::LF::suffix)))) with
    (physical (marker++LF::LF::suffix)).
 unfold physical. rewrite split_marker by assumption.
 assert (J:fromRows true marker (marker::physical (LF::suffix))=true).
 { destruct marker;[contradiction|]. unfold fromRows,joinLine. now rewrite marker_equal. }
 cbn [headRow tailRows]. rewrite J. repeat split.
Qed.
Print Assumptions delete_reopen.

(* Positive progress at a frame stop. The guard protecting FDD1 and
   the sentinel cannot swallow an editable paragraph separator. *)
Theorem frame_progress size left i back beforeFrame sep :
 i<size -> sep i=true ->
 dispatchBlank size left i back true false true true true beforeFrame sep=Erase i (i+1).
Proof.
 intros L P. apply outside_bound in L. unfold dispatchBlank,cutBlank.
 destruct back;cbn;now rewrite L,P.
Qed.
Theorem from_next_block size i right blank guarded afterFrame beforeFrame sep :
 i<size -> sep i=true ->
 dispatchBlank size i right true true true blank guarded afterFrame beforeFrame sep=Erase i (i+1).
Proof.
 intros L P. apply outside_bound in L. unfold dispatchBlank,cutBlank. cbn. now rewrite L,P.
Qed.

(* Avoid a vacuous success condition on seamCut. With one or two LFs
   the last visible separator must still be deletable. For larger gaps
   the two source LFs are retained and only the excess is consumed. *)
Definition allBlanks feeds:=match feeds with
 | S (S (S n))=>S n | _=>1 end.
Lemma accepts_join marker feeds :
 seamCut marker feeds (allBlanks feeds)=
 Some (feeds-2,LF::(marker++breaks (2-feeds))).
Proof.
 destruct feeds as [|[|[|n]]];try reflexivity.
 unfold seamCut. change (Nat.ltb 2 (S (S (S n)))) with true.
 change (S (S (S n))-2) with (S n).
 change (allBlanks (S (S (S n)))) with (S n).
 rewrite Balance.never_self. reflexivity.
Qed.
Theorem erase_and_reopen pre marker feeds suffix :
 oneLine marker -> marker<>[] -> 0<feeds ->
 exists cut value,
 seamCut marker feeds (allBlanks feeds)=Some (cut,value) /\
 let file:=splice (pre++breaks feeds++suffix) (length pre) cut value in
 file=pre++LF::(marker++LF::LF::suffix) /\
 reopenFrame file (length pre) marker true true true false=true.
Proof.
 intros M N F. pose proof (accepts_join marker feeds) as E.
 eexists. eexists. split;[exact E|]. split.
 - exact (joined_source pre _ _ _ _ _ suffix F E).
 - exact (proj1 (delete_reopen pre _ _ _ _ _ suffix M N F E)).
Qed.
Print Assumptions frame_progress.
Print Assumptions erase_and_reopen.
