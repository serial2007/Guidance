(* Native ABI arguments and heap observations for the ordinary text path.
   Input is the old root, the Qt blocks and the native damage arguments,
   never a proposed diff or replacement string. The previous-reader
   handle must denote the old units on the consulted slices. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender NativeEdit Kernel StringEditor Native Selection
 NativeEntries UnifiedEdit HistoryEntry PlanProgram IMEProgram
 QtSliceProgram QtSlices DeliveryProgram NotificationFrame QtCollateral
 QtNotification QtDelivery.
Set Implicit Arguments.

Definition captureCall paragraph
 (docs:Lookup F_EditHistory_captureUnits_31beed505b75 0 (list Row))
 (a:Args F_EditHistory_captureUnits_31beed505b75) :=
 let '(doc,(pos,(count,_))):=a in
 match docs doc,pos,count with
 | Some bs,Offset i,Offset k=>Some (boundedRead paragraph bs i k)
 | Some _,_,_=>Some []
 | None,_,_=>None end.
Theorem capture_value paragraph docs id bs pos count :
 docs id=Some bs -> validRows paragraph bs -> pos+count<=length (wire bs)-1 ->
 captureCall paragraph docs (id,(Offset pos,(Offset count,tt)))=
 Some (selected (wholeRead paragraph bs) pos count).
Proof. intros D V B. unfold captureCall. now rewrite D,bounded_equals_bulk by assumption. Qed.

Definition Grant := option (nat*nat).
Definition ordinary limit old fresh grant pos n k :=
 match nativeExtent (Some (length old)) (Some (length fresh)) (Some pos) (Some n) (Some k) with
 | None=>None
 | Some (take,put)=>linear limit grant old fresh pos take put end.
Definition qtNotice paragraph limit
 (bindings:Lookup F_SourceEdit_InputRange_recordNotification 0 Grant)
 (bases:Lookup F_SourceEdit_InputRange_recordNotification 1 Text)
 (capturing:Lookup F_SourceEdit_InputRange_recordNotification 6 (list Row))
 (prior:Lookup F_SourceEdit_InputRange_recordNotification 7 Text)
 (a:Args F_SourceEdit_InputRange_recordNotification) :=
 let '(self,(base,(size,(pos,(take,(put,(capture,(previous,_)))))))):=a in
 match bindings self,bases base,capturing capture,prior previous,size,pos,take,put with
 | Some grant,Some old,Some bs,Some mirror,Offset m,Offset i,Offset n,Offset k=>
   match nativeExtent (Some (length old)) (Some m) (Some i) (Some n) (Some k) with
   | None=>None
   | Some (used,made)=>linear limit grant mirror (wholeRead paragraph bs) i used made end
 | _,_,_,_,_,_,_,_=>None end.

(* The external Qt contract is only that data outside the damage did
   not change. No equality is required inside the notified interval. *)
Definition reports old fresh pos n k :=
 forall take put,
 nativeExtent (Some (length old)) (Some (length fresh)) (Some pos) (Some n) (Some k)=Some (take,put) ->
 outside old fresh pos take put.
Theorem from_notice paragraph limit bindings bases capturing prior self base live before extra
                    grant old bs size pos n k result :
 bindings self=Some grant -> bases base=Some old -> capturing live=Some bs ->
 prior before=Some old -> size=length (wholeRead paragraph bs) ->
 reports old (wholeRead paragraph bs) pos n k ->
 qtNotice paragraph limit bindings bases capturing prior
   (self,(base,(Offset size,(Offset pos,(Offset n,(Offset k,(live,(before,(extra,tt)))))))))=Some result ->
 result=wholeRead paragraph bs /\ size=length result.
Proof.
 intros G O V M L F. unfold qtNotice. rewrite G,O,V,M,L.
 destruct (nativeExtent _ _ _ _ _) as [[x y]|] eqn:E;[|discriminate].
 intro R. pose proof (actual_bounds old (wholeRead paragraph bs) pos n k E) as B.
 assert (H:result=wholeRead paragraph bs) by
   (eapply successful_linear;[exact B|exact (F x y E)|exact R]).
 split;[exact H|now rewrite H].
Qed.

Record ObservedRoot := contents { owner:Root; size:nat; value:option Text }.
Definition checkProjection
 (plans:Lookup F_UndoHistory_ProjectionInput_matches 0 Offer)
 (roots:Lookup F_UndoHistory_ProjectionInput_matches 1 Root)
 (reads:Lookup F_UndoHistory_ProjectionInput_matches 2 ObservedRoot)
 (receipts:Lookup F_UndoHistory_ProjectionInput_matches 3 Receipt)
 (a:Args F_UndoHistory_ProjectionInput_matches) :=
 let '(self,(before,(observed,(cut,_)))):=a in
 match plans self,roots before,reads observed,receipts cut with
 | Some pending,Some original,Some current,Some actual=>
   Some (matchesPlan (shared original (basis pending)) actual (intended pending)
             (size current) (nextSize pending) (value current) (prepared pending))
 | _,_,_,_=>None end.
Theorem check_from_handles plans roots reads receipts self before observed cut plan original current c :
 plans self=Some plan -> roots before=Some original -> reads observed=Some current ->
 receipts cut=Some c ->
 checkProjection plans roots reads receipts (self,(before,(observed,(cut,tt))))=Some true ->
 original=basis plan /\ c=intended plan /\ size current=nextSize plan /\
 exists s,value current=Some s /\ prepared plan=Some s.
Proof.
 intros P R B C. unfold checkProjection. rewrite P,R,B,C. intro H. injection H as H.
 apply matching in H as [S Q]. apply same_snapshot in S. auto.
Qed.

(* All finite traces of native ordinary notifications. Each Qt view is
   an independently read document. The induction derives the next
   baseline; it is not an oracle argument to the following step. *)
Record Event := signal { extent:Grant; start:nat; removed:nat; added:nat; blocks:list Row }.
Fixpoint run paragraph limit old events :=
 match events with
 | []=>Some old
 | e::rest=>
   match ordinary limit old (wholeRead paragraph (blocks e)) (extent e) (start e) (removed e) (added e) with
   | None=>None
   | Some current=>run paragraph limit current rest end end.
Fixpoint truthful paragraph old events :=
 match events with
 | []=>True
 | e::rest=>let fresh:=wholeRead paragraph (blocks e) in
   validRows paragraph (blocks e) /\ reports old fresh (start e) (removed e) (added e) /\
   truthful paragraph fresh rest end.
Fixpoint observedEnd paragraph old events :=
 match events with []=>old | e::rest=>observedEnd paragraph (wholeRead paragraph (blocks e)) rest end.
Theorem every_prefix paragraph limit events : forall old result,
 truthful paragraph old events -> run paragraph limit old events=Some result ->
 result=observedEnd paragraph old events.
Proof.
 induction events as [|e rest IH];intros old result T H.
 - now injection H.
 - destruct T as [V [F T]]. cbn [run] in H. unfold ordinary in H.
   destruct (nativeExtent _ _ _ _ _) as [[x y]|] eqn:E;[|discriminate].
   destruct (linear _ _ _ _ _ _ _) as [next|] eqn:C;[|discriminate].
   pose proof (actual_bounds old (wholeRead paragraph (blocks e)) (start e) (removed e) (added e) E) as B.
   assert (J:next=wholeRead paragraph (blocks e)) by
     (eapply successful_linear;[exact B|exact (F x y E)|exact C]).
   subst next. exact (IH _ _ T H).
Qed.
Print Assumptions capture_value.
Print Assumptions from_notice.
Print Assumptions check_from_handles.
Print Assumptions every_prefix.
