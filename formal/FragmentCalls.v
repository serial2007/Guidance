(* Bind the local fragment branch to actual generated C++ argument types.
   The lookup supplies the contents of a live root-block document or a
   concrete unparked snapshot. No target fragment or desired output is
   added to a call. None here denotes an unmodelled call, not a C++ no-op. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender StringEditor NativeEntries UnifiedEdit HistoryEntry
 FragmentState FragmentProgram FragmentRange FragmentReplay.

Definition rangeCall (read:Lookup F_UndoHistory_State_range 0 Blocks)
 (a:Args F_UndoHistory_State_range) :=
 let '(self,(rank,(count,_))):=a in
 match read self,rank,count with
 | Some doc,Offset b,Offset (S n)=>nativeRange doc b (S n)
 | _,_,_=>None end.
Definition captureCall (read:Lookup F_UndoHistory_State_capture 0 Blocks)
 (a:Args F_UndoHistory_State_capture) :=
 let '(self,(rank,(anchorArg,(position,(count,(replacement,(closed,_))))))):=a in
 match read self,rank,anchorArg,position,count,replacement,closed with
 | Some doc,Offset b,Offset x,Offset y,Offset (S n),Offset (S m),false=>
   nativeCapture doc b x y (S n) (S m)
 | _,_,_,_,_,_,_=>None end.
Definition restoreCall (states:Lookup F_UndoHistory_State_restore 0 Snapshot)
 (docs:Lookup F_UndoHistory_State_restore 1 Blocks)
 (a:Args F_UndoHistory_State_restore) :=
 let '(self,(doc,_)):=a in
 match states self,docs doc with
 | Some s,Some lines_=>nativeRestore lines_ s false
 | _,_=>None end.

Theorem bound_window read doc pre h tail post :
 read doc=Some (pre++h::tail++post) ->
 rangeCall read (doc,(Offset (length pre),(Offset (S (length tail)),tt)))=
 Some (h,length (tape pre),length (tape pre)+length (middle h tail)).
Proof. intro H. unfold rangeCall. rewrite H. apply rank_window. Qed.

Theorem bound_capture read doc pre h tail post x y m :
 read doc=Some (pre++h::tail++post) ->
 captureCall read (doc,(Offset (length pre),(Offset x,(Offset y,
   (Offset (S (length tail)),(Offset (S m),(false,tt)))))))=
 Some (saved (length pre) h tail (S m) x y).
Proof. intro H. unfold captureCall. rewrite H. apply captured_fragment. Qed.

(* The saved argument is defined by its producer at a prior program point.
   The handle of the destination document need not be the original handle. *)
Theorem capture_restore src get dst sourceId snapshotId destId
    pre h tail live rest post x y :
 src sourceId=Some (pre++h::tail++post) ->
 dst destId=Some (pre++live::rest++post) ->
 get snapshotId=captureCall src
    (sourceId,(Offset (length pre),(Offset x,(Offset y,
       (Offset (S (length tail)),(Offset (S (length rest)),(false,tt))))))) ->
 restoreCall get dst (snapshotId,(destId,tt))=
 Some (tape (pre++h::tail++post)).
Proof.
 intros S D K. unfold restoreCall. rewrite K,D.
 rewrite (bound_capture _ _ _ _ _ _ _ _ _ S). apply restore_fragment.
Qed.

(* The preflight and the step use the same direction and the same live
   receiver. This projection begins after successful preflight, before
   transfer. Its domain is a local, ordinary, untrimmed history command. *)
Record Stacks := stacks { past:list FragmentReplay.Entry; future:list FragmentReplay.Entry }.
Definition atStep (owners:Lookup F_UndoHistory_step 0 Stacks)
                  (hosts:Lookup F_UndoHistory_step 1 View) (args:Args F_UndoHistory_step) :=
 let '(receiver,(edit,(redo,_))):=args in
 match owners receiver,hosts edit with
 | Some stacks0,Some active=>
   let from:=if redo then future stacks0 else past stacks0 in
   let to:=if redo then past stacks0 else future stacks0 in
   match step active from to with
   | Some (v,remaining,moved)=>Some (v,if redo then stacks moved remaining else stacks remaining moved)
   | None=>None end
 | _,_=>None end.

Theorem selected_stack owners hosts self edit (forward:bool) pre h t live rest post x y u w pair
                       oldRoot oldId root id src dst :
 let v:=shown (pre++live::rest++post) (AuthoringProgram.requireSide pair) root id u w in
 let cmd:=endpoint pre h t rest x y pair oldRoot oldId in
 let inv:=endpoint pre live rest t u w (AuthoringProgram.invertStops pair) root id in
 hosts edit=Some v ->
 owners self=Some (if forward then stacks dst (cmd::src) else stacks (cmd::src) dst) ->
 atStep owners hosts (self,(edit,(forward,tt)))=
 Some (installed pre h t post x y (AuthoringProgram.restoreSide pair) oldRoot oldId,
       if forward then stacks (inv::dst) src else stacks src (inv::dst)).
Proof.
 intros v cmd inv D S. unfold atStep. rewrite S,D. destruct forward;
 cbn [past future];unfold v,cmd;now rewrite restore_step.
Qed.
Print Assumptions bound_window.
Print Assumptions capture_restore.
Print Assumptions selected_stack.
