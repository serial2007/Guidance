(* Native signatures with typed heap lookups. Calls outside the indicated
   branches are left uninterpreted. Live IDs can differ from snapshot IDs. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender StringEditor NativeEntries UnifiedEdit HistoryEntry
 IndexedRows Reload Lifetime Damage Pieces WriteState WriteExec AuthoringProgram FragmentState FragmentProgram
 FragmentReplay FragmentCommit TableState TableHistoryProgram CellReplay
 GridHistory FrameRoute WholeReplay.

Definition fullRange (read:Lookup F_UndoHistory_State_range 0 Blocks)
                     (args:Args F_UndoHistory_State_range) :=
 let '(id,(rank,_)):=args in
 match read id,rank with
 | Some (h::t),Negative (S _)=>Some (0,length (tape (h::t))-1)
 | _,_=>None end.
Definition fullCapture (read:Lookup F_UndoHistory_State_capture 0 Blocks)
                       (args:Args F_UndoHistory_State_capture) :=
 let '(id,(rank,(a,(p,(n,(m,_)))))):=args in
 match read id,rank,a,p,n,m with
 | Some d,Negative (S _),Offset x,Offset y,Offset l,Offset r=>captureWhole d x y l r
 | _,_,_,_,_,_=>None end.
Definition fullRestore (get:Lookup F_UndoHistory_State_restore 0 Whole)
                       (docs:Lookup F_UndoHistory_State_restore 1 Blocks)
                       (args:Args F_UndoHistory_State_restore) :=
 let '(self,(id,_)):=args in
 match get self,docs id with
 | Some s,Some (_::_)=>Some (restoreWhole s)
 | _,_=>None end.

Theorem full_calls read get docs id self dest h t head rest x y l r closed :
 read id=Some (h::t) -> docs dest=Some (head::rest) ->
 get self=fullCapture read (id,(Negative 1,(Offset x,(Offset y,
   (Offset l,(Offset r,(closed,tt))))))) ->
 fullRange read (id,(Negative 1,(Offset l,tt)))=Some (0,length (tape (h::t))-1) /\
 fullRestore get docs (self,(dest,tt))=Some (tape (h::t)).
Proof.
 intros R D G. unfold fullRange,fullRestore. rewrite G,D. unfold fullCapture.
 rewrite R,capture_all,restore_all. auto.
Qed.

Definition initialCall (view:Lookup F_UndoHistory_State_ownsInitial 0 (bool*bool*nat*nat))
                       (args:Args F_UndoHistory_State_ownsInitial) :=
 match view (fst args) with
 | Some (inGrid,valid,opening,pos)=>Some (ownsInitial inGrid valid opening pos)
 | None=>None end.
Theorem table_face view cursor b opening pos :
 view cursor=Some (true,b,opening,pos) ->
 (initialCall view (cursor,tt)=Some true <-> b=true /\ opening<pos).
Proof.
 intro V. unfold initialCall. cbn [fst]. rewrite V. split.
 - intro H. apply initial_ownership. now injection H.
 - intro H. now rewrite (proj2 (initial_ownership _ _ _) H).
Qed.

Definition paddingCall (live:Lookup F_UndoHistory_GridState_restorePadding 0 Property)
                       (old:Lookup F_UndoHistory_GridState_restorePadding 1 Property)
                       (args:Args F_UndoHistory_GridState_restorePadding) :=
 let '(x,(y,_)):=args in
 match live x,old y with
 | Some l,Some o=>Some (vertical o l)
 | _,_=>None end.
Theorem padding_fields live old x y l o :
 live x=Some l -> old y=Some o ->
 paddingCall live old (x,(y,tt))=
 Some (property (topPad o) (bottomPad o) (otherProperties l) (hostIndex l) (TableState.body l)).
Proof. intros L O. unfold paddingCall. now rewrite L,O,padding_only. Qed.

Definition locate (targets:Lookup F_UndoHistory_GridTarget_resolve 0 Target)
                  (docs:Lookup F_UndoHistory_GridTarget_resolve 1 Located)
                  (args:Args F_UndoHistory_GridTarget_resolve) :=
 let '(id,(doc,_)):=args in
 match targets id,docs doc with
 | Some k,Some d=>resolveTarget k d true false
 | _,_=>None end.
Definition shapeCall (keys:Lookup F_UndoHistory_State_shape 0 Target)
                     (tables:Lookup F_UndoHistory_State_shape 1 Table)
                     (args:Args F_UndoHistory_State_shape) :=
 let '(id,(frameId,(a,(p,_)))):=args in
 match keys id,tables frameId,a,p with
 | Some k,Some t,Offset x,Offset y=>Some (captureShape k t x y)
 | _,_,_,_=>None end.
Theorem geometry_calls keys tables targets docs id frame key doc k d saved live a p x y :
 keys id=Some k -> tables frame=Some saved -> targets key=Some k -> docs doc=Some d ->
 locate targets docs (key,(doc,tt))=Some live -> sameSlots k saved live ->
 exists s t back again inverse,
 shapeCall keys tables (id,(frame,(Offset a,(Offset p,tt))))=Some s /\
 shapeStep s d x y=Some (t,back) /\
 shapeStep back (refreshed d t) a p=Some (again,inverse) /\
 sameData again live /\ start back=x /\ stop back=y /\ start inverse=a /\ stop inverse=p.
Proof.
 intros K T A D L S. unfold locate in L. rewrite A,D in L.
 apply resolve_exact in L as [_ [_ F]]. unfold shapeCall. rewrite K,T.
 destruct (shape_roundtrip k saved live d a p x y F S) as [b [c [i H]]].
 exists (captureShape k saved a p),(applyShape (captureShape k saved a p) live),b,c,i. split;[reflexivity|exact H].
Qed.

Record Stacks := stacks { backStack:list Command; forwardStack:list Command }.
Definition stepCall (owners:Lookup F_UndoHistory_step 0 Stacks)
                    (hosts:Lookup F_UndoHistory_step 1 View) (args:Args F_UndoHistory_step) :=
 let '(self,(edit,(redo,_))):=args in
 match owners self,hosts edit with
 | Some st,Some v=>
   let from:=if redo then forwardStack st else backStack st in
   let to:=if redo then backStack st else forwardStack st in
   match replayWhole v from to with
   | Some (next,rest,moved)=>Some (next,if redo then stacks moved rest else stacks rest moved)
   | None=>None end
 | _,_=>None end.

Theorem step_commit owners hosts self edit (forward:bool) cap repair readings host h
                    first tail new more a p x y n m pair target savedId nowId src dst :
 consistentBuffers h host target -> dormant h=false ->
 soundRoot (image host) -> soundRoot target ->
 unchanged (stamp host) (atStart readings) -> unchanged (stamp host) (atSwap readings) ->
 let cmd:=make first tail a p n m pair target savedId in
 let inv:=make new more x y m n (invertStops pair) (image host) nowId in
 hosts edit=Some (shown (new::more) (requireSide pair) (image host) nowId x y) ->
 owners self=Some (if forward then stacks dst (cmd::src) else stacks (cmd::src) dst) ->
 exists v,
 stepCall owners hosts (self,(edit,(forward,tt)))=
   Some (v,if forward then stacks (inv::dst) src else stacks src (inv::dst)) /\
 v=project first tail a p (restoreSide pair) target savedId /\
 installedCorrectly host target (onRestored cap repair readings host h (source v)).
Proof.
 intros B D P T X Y cmd inv H O. exists (project first tail a p (restoreSide pair) target savedId).
 split.
 - unfold stepCall. rewrite H,O. destruct forward;cbn [backStack forwardStack];unfold cmd;now rewrite whole_step.
 - split;[reflexivity|]. apply active_correct;assumption.
Qed.
Print Assumptions full_calls.
Print Assumptions table_face.
Print Assumptions padding_fields.
Print Assumptions geometry_calls.
Print Assumptions step_commit.

(* Fresh, non-source, non-resizing record. Both starting blocks are
   unlisted table paragraphs. Derive the capture arguments rather than
   taking block counts, position or a target fragment from the caller. *)
Definition normalizedCall
 (blocks:Lookup F_EditHistory_normalizeExtent 0 Edge)
 (oldEnd:Lookup F_EditHistory_normalizeExtent 1 nat)
 (next:Lookup F_EditHistory_normalizeExtent 2 Edge)
 (newEnd:Lookup F_EditHistory_normalizeExtent 3 nat)
 (args:Args F_EditHistory_normalizeExtent) :=
 let '(prev,(left,(now,(right,_)))):=args in
 match blocks prev,oldEnd left,next now,newEnd right with
 | Some a,Some x,Some b,Some y=>Some (normalizeExtent a b x y)
 | _,_,_,_=>None end.
Definition extentCall (read:Lookup F_EditHistory_extent 0 (list ObservedRow*CellInfo))
                      (args:Args F_EditHistory_extent) :=
 let '(id,(pos,_)):=args in
 match read id,pos with
 | Some (bs,cell),Offset endPos=>Some (extent bs cell endPos)
 | _,_=>None end.
Definition groupedCall (read:Lookup F_EditHistory_sameGroup 0 Site)
                       (args:Args F_EditHistory_sameGroup) :=
 let '(old,(n,(new,(m,_)))):=args in
 match read old,n,read new,m with
 | Some a,Offset l,Some b,Offset r=>Some (sameGroup a l b r)
 | _,_,_,_=>None end.
Theorem grouping_bounds read old new n m a b :
 read old=Some a -> read new=Some b ->
 groupedCall read (old,(Offset n,(new,(Offset m,tt))))=Some true ->
 FrameRoute.common a n b m.
Proof.
 intros A B. unfold groupedCall. rewrite A,B. intro H.
 apply FrameRoute.same_group_safe. now injection H.
Qed.
Theorem extent_bound read id rows cell pos n :
 read id=Some (rows,cell) ->
 extentCall read (id,(Offset pos,tt))=Some (S n) -> pos<=cellLast cell.
Proof.
 intro R. unfold extentCall. rewrite R. intro E.
 apply (FrameRoute.inside_cell rows). congruence.
Qed.

Definition DocumentId := HistoryEntry.slot (signature F_UndoHistory_State_capture) 0.
Definition recordedArgs (owners:Lookup F_UndoHistory_record 0 (Extents*DocumentId))
                        (args:Args F_UndoHistory_record) : option (Args F_UndoHistory_State_capture) :=
 let '(self,(p,(n,(m,_)))):=args in
 match owners self,p,n,m with
 | Some (e,doc),Offset pos,Offset removed,Offset added=>
   let '(rank,l,r):=match recordScope e pos removed added with
     | InCell i take put=>(Offset i,take,put)
     | AllFrames take put=>(Negative 1,take,put) end in
   Some (doc,(rank,(Offset pos,(Offset pos,(Offset l,(Offset r,(false,tt)))))))
 | _,_,_,_=>None end.
Theorem record_capture_restore owners self doc read get docs h t live more state dest
     e pos removed added blocks ends next ends' prev left now right x y :
 owners self=Some (e,doc) -> read doc=Some (h::t) -> docs dest=Some (live::more) ->
 blocks prev=Some (oldSide e) -> next now=Some (newSide e) ->
 ends left=Some (pos+removed) -> ends' right=Some (pos+added) ->
 normalizedCall blocks ends next ends' (prev,(left,(now,(right,tt))))=Some (x,y) ->
 (cellLast (atCell (lead (oldSide e)))<x \/ cellLast (atCell (lead (newSide e)))<y \/
   grid (lead (oldSide e))<>grid (lead (newSide e))) ->
 let call:=recordedArgs owners (self,(Offset pos,(Offset removed,(Offset added,tt)))) in
 get state=(match call with Some a=>fullCapture read a | None=>None end) ->
 fullRestore get docs (state,(dest,tt))=Some (tape (h::t)).
Proof.
 intros O R D B N X Y Z C. unfold normalizedCall in Z. rewrite B,N,X,Y in Z. injection Z as Z.
 pose proof (FrameRoute.crossing_requires_document e pos removed added) as H.
 cbv zeta in H. rewrite Z in H. destruct H as [l [r M]];[tauto|].
 unfold recordedArgs. rewrite O,M. cbv zeta. intro G.
 exact (proj2 (full_calls read get docs doc state dest h t live more
     pos pos l r false R D G)).
Qed.
Print Assumptions grouping_bounds.
Print Assumptions extent_bound.
Print Assumptions record_capture_restore.
