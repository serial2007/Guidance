(* Native damage comes from Qt. Widths, narrowing, extra receipts,
   object ordinal, admissible draft reuse, and both physical source
   cuts are computed. Only the external damage contract is used to
   conclude equality of regions never included in this callback. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering Kernel Native NativeEdit StringEditor
 Rank Balance Selection Restriction SourceMarkup LocationLoop DelimiterCuts
 QtSliceProgram QtSlices Notice PlanProgram DeliveryProgram NotificationFrame
 QtNotification QtCollateral QtCalls QtDelivery NativeEnvelope
 OwnerPath OwnerReplay CellSpellingProgram CellSpelling RecoveryPath RecoveryTotal
 StructuralProgram StructuralRoute ObservedRecovery WholeGap TotalRecovery
 NotificationPairing ReceiptCut OccurrenceClosure RecoveryEnd.
Set Implicit Arguments.

(* Native captures of the two outer intervals independently decide
   whether there are changes outside the command's actual replacement. *)
Definition observation paragraph bs old p n a x y root dest epoch editing :=
 let view:=wholeRead paragraph bs in
 seen root dest epoch editing (negb (quiet old view p n a x y))
      (receipt a x y) (length view) (Some (boundedRead paragraph bs a y)).

Definition locatedResult paragraph bs before old observed ordinal (id:ObjectKey) pos
  i k limit isolated live groups ws base runs reader encode :=
 let fresh:=wholeRead paragraph bs in
 exists c,
   let result:=replayResult old c isolated live groups ws base i k runs reader encode in
   let clipped:=interval (i-base) (i+k-base) (all runs) in
   splice before i 1 (boundedRead paragraph bs i k)=fresh /\
   RecoveryTotal.nth observed ordinal=Some (Some id) /\ beginAt c=pos /\
   (exists width,firstn (low c) result=firstn (low c) (units old) /\
                 skipn (low c+width) result=skipn (high c) (units old)) /\
   ((exists w,DelimiterCuts.In w ws /\ rawText (reader w)=isolated /\
        rawText (reader w)=live /\ rows (reader w)=groups /\ groups<>[] /\
        committed old (low c) (high c) (fragment w) result limit) \/
    (Failed isolated live groups (map (RecoveryEnd.observe reader) ws) /\
       result=splice (units old) pos (past c-pos) (units (encode clipped)) /\
       committed old pos (past c) (encode clipped) result limit)).

Theorem native_one paragraph bs before old refs prose observed
   limit lo hi p reported inserted n k at_ put stop
   root dest epoch editing offer isolated live groups ws base runs reader encode :
 let view:=wholeRead paragraph bs in
 let e:=observation paragraph bs before p n at_ 1 put root dest epoch editing in
 nativeExtent (Some (length before)) (Some (length view)) (Some p)
     (Some reported) (Some inserted)=Some (n,k) ->
 nativeRestrict limit lo hi (Some p) (Some n) (Some k)=Some (at_,1,put,stop) ->
 outside before view p n k ->
 QtCollateral.reconcile before view p (at_-p) 1 put (n-(at_-p)-1)=view /\
 chooseValue limit offer e p reported inserted=Some (boundedRead paragraph bs at_ put) /\
 (collateral e=true -> approve limit offer e p reported inserted=false) /\
 (collateral e=false ->
   Nat.leb (length before) limit=true -> Nat.leb (length view) limit=true ->
   let ts:=tokens refs (units old) in
   length before=columns (countOf prose) ts ->
   forall ordinal id pos, resolve prose ts observed at_=Some (ordinal,id,pos) ->
   locatedResult paragraph bs before old observed ordinal id pos at_ put limit
     isolated live groups ws base runs reader encode).
Proof.
 intros view e E R Outside.
 destruct (@actual_envelope before view limit lo hi p reported inserted n k at_ 1 put stop
     E R Outside) as [P [X [Y [Read Same]]]].
 split;[exact Read|]. split;[now rewrite never_substitute|]. split.
 - intro C. destruct (approve _ _ _ _ _ _) eqn:A;[|reflexivity].
   apply accepted_exact in A. destruct A as [_ [N _]]. congruence.
 - intros No L M ts D ordinal id pos Resolve.
   assert (Q:quiet before view p n at_ 1 put=true).
   { change (negb (quiet before view p n at_ 1 put)=false) in No.
     now destruct (quiet _ _ _ _ _ _ _). }
   destruct (@shape before view p reported inserted n k E)
     as [tail [mo [mn [O [F [_ [_ [A B]]]]]]]].
   rewrite Q in Same.
   set (l:=at_-p) in *. set (r:=n-l-1) in *.
   rewrite X,!StringEditor.assoc in O. rewrite Y,!StringEditor.assoc in F.
   rewrite X,Y in Outside,Same. rewrite <-P in Same,Resolve |- *.
   exact (@notification_whole paragraph bs before old refs prose observed ordinal id pos
      limit p l put r tail mo mn isolated live groups ws base runs reader encode
      D O F L M A B Outside Same Resolve).
Qed.

(* Prepare the whole proof from raw p, removed, added. A failed layout
   gate or a non-single receipt is recorded as a distinct branch, not
   silently assigned the single object's postcondition. *)
Definition classified paragraph bs before old refs prose observed
  limit lo hi p reported inserted root dest epoch editing offer
  isolated live groups ws base runs reader encode :=
 let view:=wholeRead paragraph bs in
 match nativeExtent (Some (length before)) (Some (length view)) (Some p)
     (Some reported) (Some inserted) with
 | None=>forall binding,ordinary limit before view binding p reported inserted=None
 | Some (n,k)=>
   match nativeRestrict limit lo hi (Some p) (Some n) (Some k) with
   | None=>forall binding v,linear limit binding before view p n k=Some v -> v=view
   | Some (at_,x,y,_) =>
     let e:=observation paragraph bs before p n at_ x y root dest epoch editing in
     QtCollateral.reconcile before view p (at_-p) x y (n-(at_-p)-x)=view /\
     chooseValue limit offer e p reported inserted=Some (boundedRead paragraph bs at_ y) /\
     (collateral e=true -> approve limit offer e p reported inserted=false) /\
     (x=1 -> collateral e=false -> Nat.leb (length before) limit=true ->
       Nat.leb (length view) limit=true ->
       let ts:=tokens refs (units old) in
       length before=columns (countOf prose) ts ->
       forall ordinal id pos,resolve prose ts observed at_=Some (ordinal,id,pos) ->
       locatedResult paragraph bs before old observed ordinal id pos at_ y limit
         isolated live groups ws base runs reader encode)
   end end.

Theorem signal_to_reopen paragraph bs before old refs prose observed
    limit lo hi p reported inserted root dest epoch editing offer
    isolated live groups ws base runs reader encode :
 reports before (wholeRead paragraph bs) p reported inserted ->
 classified paragraph bs before old refs prose observed limit lo hi p reported inserted
    root dest epoch editing offer isolated live groups ws base runs reader encode.
Proof.
 intro Contract. unfold classified,ordinary. set (view:=wholeRead paragraph bs) in *.
 destruct (nativeExtent _ _ _ _ _) as [[n k]|] eqn:E;[|intro;reflexivity].
 specialize (Contract n k E).
 destruct (nativeRestrict _ _ _ _ _ _) as [[[[a x] y] stop]|] eqn:R.
 - pose proof (@actual_envelope before view limit lo hi p reported inserted n k a x y stop
     E R Contract) as [_ [_ [_ [Read _]]]].
   split;[exact Read|]. split;[now rewrite never_substitute|]. split.
   + intro C. destruct (approve _ _ _ _ _ _) eqn:H;[|reflexivity].
     apply accepted_exact in H. destruct H as [_ [Q _]]. congruence.
   + intro X. subst x.
     exact (proj2 (proj2 (proj2 (@native_one paragraph bs before old refs prose observed
      limit lo hi p reported inserted n k a y stop root dest epoch editing offer
      isolated live groups ws base runs reader encode E R Contract)))).
 - intros binding v H. eapply successful_linear;[exact (actual_bounds _ _ _ _ _ E)|exact Contract|exact H].
Qed.
Print Assumptions native_one.
Print Assumptions signal_to_reopen.
