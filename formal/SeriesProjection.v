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

(* Compare to the original observation, not to the command's own inverse.
   The middle phase can have a third width when a projection is folded. *)

(* A negative control: an involution that drops metadata on BOTH reads
   could satisfy an inverse-only check. The forward frame fixes every
   observed component, even when every text unit is identical. *)

(* A projection can widen the previous input at either end. A temporary
   document holds the live union. Undo the initial edit at the relative
   rank in that document, then capture exactly the resulting union. *)
Definition foldLocal start (pre old middle suffix:list A) finalWidth :=
 let temp:=pre++middle++suffix in
 let rebuilt:=replayParts [span (length pre) old (length middle)] temp in
 span start (selectSpan rebuilt 0 (length rebuilt)) finalWidth.

End Projection.
