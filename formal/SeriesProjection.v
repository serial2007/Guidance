(* The producer receives ranks and widths, never saved contents.
   Derive each payload by reading the original document. The complementary
   gaps belong to neither direction of the command. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rank Balance StringEditor NativeEdit Restriction
 Transfer Kernel RefHistoryProgram RefHistory SeriesProgram SparseReplay.
Set Implicit Arguments.

Section Projection.
Variable A:Type.
Implicit Types (doc:list A) (q:Schedule A) (spanList:list (Span A)).

(* A projection installs live replacements from right to left using the
   original ranks. This producer is independent of the ascending replay
   of the compact history entry and the full-snapshot reference. *)
Fixpoint applyDescending q base doc : list A :=
 match q with
 | End _=>doc
 | Change gap old middle fresh more=>
   let first:=base+length gap in let stop:=first+length old in
   let later:=applyDescending more stop doc in
   firstn first later ++ fresh ++ skipn stop later
 end.
Theorem installed_rows q : forall prefix,
 applyDescending q (length prefix) (prefix++unitsAt Old q)=prefix++unitsAt Final q.
Proof.
 induction q as [tail|gap old mid fresh more IH];intro p;[reflexivity|].
 cbn [applyDescending unitsAt choose]. rewrite <-!length_app.
 rewrite (app_assoc p gap),(app_assoc (p++gap) old),IH.
 rewrite read_after,<-(app_assoc (p++gap) old),read_prefix.
 now rewrite <-app_assoc.
Qed.

Fixpoint windows q from to base :=
 match q with
 | End _=>[]
 | Change g a b c more=>
   let i:=base+length g in let n:=length (choose from a b c) in
   group i n (length (choose to a b c)) :: windows more from to (i+n)
 end.
Theorem actual_snapshot q from to : forall prefix,
 storeAll (prefix++unitsAt from q) (windows q from to (length prefix))=
 snapshot from to (length prefix) q.
Proof.
 induction q as [tail|gap a b c more IH];intro prefix;[reflexivity|].
 cbn [windows unitsAt snapshot]. unfold storeAll in *. cbn [map storeSpan left beforeCount afterCount].
 rewrite <-length_app, (app_assoc prefix gap).
 rewrite <-length_app,(app_assoc (prefix++gap) (choose from a b c)).
 rewrite IH. unfold storeSpan,selectSpan. cbn [left beforeCount afterCount].
 rewrite <-(app_assoc (prefix++gap)),read_after,read_prefix. reflexivity.
Qed.
Lemma unfold_step q from to permit src dst :
 let xs:=snapshot from to 0 q in let doc:=unitsAt to q in
 xs<>[] -> legalPlan q from to 0 0 permit ->
 dispatch doc permit (xs::src) dst=
 (true,unitsAt from q,src,snapshot to from 0 q::dst).
Proof.
 intros xs doc N OK.
 pose proof (plan_ready q from to 0 0 permit OK) as H.
 change (orderedParts (length doc) 0 0 xs permit=true) in H.
 rewrite (proj1 (@successful_inverse A doc xs permit src dst N H)).
 pose proof (captured q from to [] 0) as I.
 pose proof (replay_exact q from to []) as R.
 cbn [length app] in I,R. unfold xs,doc. now rewrite I,R.
Qed.

(* Compare to the original observation, not to the command's own inverse.
   The middle phase can have a third width when a projection is folded. *)
Theorem projection_cycle q checkOld checkNew src dst :
 windows q Old Final 0<>[] ->
 legalPlan q Old Final 0 0 checkNew -> legalPlan q Final Old 0 0 checkOld ->
 let saved:=unitsAt Old q in let current:=unitsAt Final q in
 let cmd:=storeAll saved (windows q Old Final 0) in
 let back:=storeAll current (windows q Final Old 0) in
 cmd=register 0 0 q /\
 dispatch current checkNew (cmd::src) dst=(true,saved,src,back::dst) /\
 dispatch saved checkOld (back::dst) src=(true,current,dst,cmd::src).
Proof.
 intros N H K saved current cmd back.
 pose proof (actual_snapshot q Old Final []) as X.
 pose proof (actual_snapshot q Final Old []) as Y.
 cbn [length app] in X,Y. unfold cmd,back,saved,current.
 rewrite X,Y,registration. split;[reflexivity|]. split;apply unfold_step;
 try assumption;destruct q;[contradiction|discriminate|contradiction|discriminate].
Qed.

(* A negative control: an involution that drops metadata on BOTH reads
   could satisfy an inverse-only check. The forward frame fixes every
   observed component, even when every text unit is identical. *)
Theorem saved_field q from to prefix (observe:A->Text) :
 let doc:=prefix++unitsAt from q in
 let requests:=windows q from to (length prefix) in
 map observe (replayParts (storeAll doc requests) (prefix++unitsAt to q))=
 map observe doc.
Proof. cbv zeta. now rewrite actual_snapshot,replay_exact. Qed.

(* A projection can widen the previous input at either end. A temporary
   document holds the live union. Undo the initial edit at the relative
   rank in that document, then capture exactly the resulting union. *)
Definition foldLocal start (pre old middle suffix:list A) finalWidth :=
 let temp:=pre++middle++suffix in
 let rebuilt:=replayParts [span (length pre) old (length middle)] temp in
 span start (selectSpan rebuilt 0 (length rebuilt)) finalWidth.
Lemma local_rebuild start (pre old middle suffix:list A) width :
 foldLocal start pre old middle suffix width=span start (pre++old++suffix) width.
Proof.
 unfold foldLocal. cbn [replayParts prior rank replacing].
 rewrite read_prefix, <-length_app, (app_assoc pre middle suffix),read_after.
 unfold selectSpan. cbn [skipn]. f_equal.
 generalize (pre++old++suffix). intro xs. induction xs;cbn;congruence.
Qed.
Theorem widened_projection prefix pre old middle suffix final post :
 let cmd:=foldLocal (length prefix) pre old middle suffix (length final) in
 let doc:=prefix++final++post in
 let saved:=prefix++(pre++old++suffix)++post in
 replayParts [cmd] doc=saved /\
 replayParts (captureInverse 0 0 [cmd] doc) saved=doc.
Proof.
 intros cmd doc saved. unfold cmd,doc,saved. rewrite local_rebuild.
 pose proof (one_undo_one_redo
   (RefHistory.Change prefix (pre++old++suffix) (pre++middle++suffix) final (End post))) as H.
 cbv zeta in H. rewrite registration in H.
 cbn [snapshot unitsAt choose app Nat.add] in H.
 destruct H as [U [R _]]. rewrite U in R. auto.
Qed.
End Projection.
Print Assumptions actual_snapshot.
Print Assumptions projection_cycle.
Print Assumptions saved_field.
Print Assumptions widened_projection.
