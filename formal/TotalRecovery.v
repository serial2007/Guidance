(* The object position and the two physical cuts are computed. The caller
   need not split the token list, split a Qt fragment, assume a match or
   assume the absence of a match. General edits can own a wider grant
   than their first and last selected glyphs. These intervals must not be
   confused at the source builder. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender NativeEdit Operations Rendering Rank Balance Selection
  StringEditor SourceRows SourceMarkup ScopeBoundaries DelimiterLocation
  QtSliceProgram QtSlices PlanProgram DeliveryProgram NotificationFrame
  OwnerPath OwnerReplay QtOwnership ReceiptCut NotificationPairing
  OccurrenceClosure CellSpellingProgram CellSpelling RecoveryPath RecoveryTotal
  ObjectBinding ObservedRecovery StructuralProgram StructuralRoute WholeGap
  UnifiedPairing.
Set Implicit Arguments.

Definition contiguous old c isolated live rows candidates encode start stop base runs :=
 deliver old (low c) (high c) (beginAt c) (past c) isolated live rows
         candidates encode start stop base runs.

(* No trusted lexical split, raw proposal location or candidate acceptance.
   The two remaining inputs on the object side are the observed ordinary
   column widths and the immutable object stream. *)
Theorem bound_delivery paragraph bs (before:Text) old refs prose observed n id pos
  limit p l k r tail mo mn isolated live blocks candidates base runs encode :
 let ts:=tokens refs (units old) in
 let view:=wholeRead paragraph bs in
 let at_:=p+l in
 let count:=countOf prose in
 length before=columns count ts -> length before=p+l+1+r+tail ->
 length view=p+l+k+r+tail ->
 Nat.leb (length before) limit=true -> Nat.leb (length view) limit=true ->
 (mo=true -> tail=0) -> (mn=true -> tail=0) ->
 outside before view p (l+1+r) (l+k+r) ->
 retained (equalSlice (selected before) (selected view)) (receipt at_ 1 k)
          p (l+1+r) (l+k+r) None=true ->
 resolve prose ts observed at_=Some (n,id,pos) ->
 exists c pre t post,
   let result:=contiguous (units old) c isolated live blocks candidates encode at_ (at_+k) base runs in
   let clipped:=interval (at_-base) (at_+k-base) (all runs) in
   ts=pre++t::post /\ identityOf t=Some id /\
   RecoveryTotal.nth observed n=Some (Some id) /\
   splice before at_ 1 (boundedRead paragraph bs at_ k)=view /\
   toRaw limit p l 1 k r tail mo mn (StringEditor.size old) (mapped count ts)=Some c /\
   pos=rawSize pre /\ beginAt c=pos /\ past c=pos+length (slice t) /\
   (exists width,firstn (low c) result=firstn (low c) (units old) /\
                 skipn (low c+width) result=skipn (high c) (units old)) /\
   ((exists earlier choice later,
       candidates=earlier++choice::later /\ Failed isolated live blocks earlier /\
       accepted isolated live blocks choice /\
       result=splice (units old) (low c) (high c-low c) (RecoveryPath.wire choice)) \/
    (Failed isolated live blocks candidates /\
       result=flat_map slice pre++encode clipped++flat_map slice post)).
Proof.
 intros ts view at_ count D O N L M A B Outside Stable R.
 apply resolved_iff in R as [pre [t [post [E [I [K [P [F [_ [Key Q]]]]]]]]]].
 fold count in K,P.
 destruct (@total_single refs (units old) count pre t post E K) as [c [C [U Z]]].
 fold ts in C. rewrite <-D,O,P in C.
 assert (One:1<>0) by discriminate.
 destruct (@read_and_bind paragraph bs before limit p l 1 k r tail mo mn O N L M A B
           (or_introl One) Outside Stable) as [Binding Change].
 assert (Lookup:toRaw limit p l 1 k r tail mo mn (StringEditor.size old) (mapped count ts)=Some c).
 { unfold toRaw. unfold range in Binding. fold view in Binding. rewrite O,N in Binding.
   rewrite Binding. exact C. }
 assert (End:past c=pos+length (slice t)).
 { rewrite Z,Q,raw_join,raw_cons. unfold rawSize. cbn [flat_map length]. now rewrite zero. }
 apply cut_sound in C as [_ [_ [_ [Lo [Hi [S [[Bad _]|[_ [Mid _]]]]]]]]];[discriminate|].
 assert (LE:beginAt c<=past c) by (eapply trans;[apply le_S,le_n|exact Mid]).
 assert (All:low c<=high c) by exact (trans Lo (trans LE Hi)).
 exists c,pre,t,post. cbn zeta.
 split;[exact E|]. split;[exact I|]. split;[exact Key|]. split;[exact Change|].
 split;[exact Lookup|]. split;[exact Q|]. split;[congruence|]. split;[exact End|]. split.
 - unfold contiguous. now apply protected_wings.
 - destruct (past c) as [|h] eqn:H;[inversion Mid|].
   pose proof (@total_delivery (units old) (low c) (high c) (low c) (high c)
        (Some (beginAt c)) (Some h) true isolated live blocks candidates encode
        at_ (at_+k) base runs (le_n _) All (le_n _) S) as T.
   rewrite (@exact_inner _ _ _ _ Lo LE Hi) in T.
   destruct T as [_ [_ [_ [Accept|[Reject W]]]]].
   + left. unfold contiguous. now rewrite H.
   + right. split;[exact Reject|]. unfold contiguous. rewrite H,W.
     rewrite End,U,Q,sub_plus.
     pose proof (lex_exact (length (units old)) refs None (units old)) as LEX.
     change (flat_map slice ts=units old) in LEX. rewrite E,DelimiterCuts.join_slices in LEX.
     cbn [flat_map] in LEX. rewrite <-LEX. apply write_exact.
Qed.
Print Assumptions bound_delivery.
