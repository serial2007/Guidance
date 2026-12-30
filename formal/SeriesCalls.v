(* Typed observations of the retained heap at the native call sites.
   The projections return None outside the indicated C++ branch, including
   stale handles. A rejected replay returns the original state instead. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender StringEditor NativeEntries UnifiedEdit HistoryEntry
 RefHistoryProgram RefHistory ListHistory SeriesProgram SparseReplay
 SeriesProjection TraceHistory ListReplay MergedRanges.
Import LocalLists.
Set Implicit Arguments.

Record Registered := registered {
 rowIndex:nat; single:bool; previousCount:nat; liveCount:nat;
 sealed:bool; splitCommand:bool; absent:bool; latest:Head
}.
Definition registrationCall
 (read:Lookup F_UndoHistory_record 0 (nat->nat->nat->option Registered))
 (args:Args F_UndoHistory_record) :=
 let '(self,(pos,(n,(m,_)))):=args in
 match read self,pos,n,m with
 | Some observe,Offset p,Offset x,Offset y=>
   match observe p x y with
   | Some r=>Some (splitAt (latest r) (rowIndex r) (single r)
     (previousCount r) (liveCount r) (sealed r) (splitCommand r) (absent r))
   | None=>None end
 | _,_,_,_=>None end.
Definition mergeCall (read:Lookup F_UndoHistory_State_continues 0 Head)
                     (args:Args F_UndoHistory_State_continues) :=
 let '(self,(r,(local,(n,(m,(closed,_)))))):=args in
 match read self,r,n,m with
 | Some old,Offset i,Offset x,Offset y=>Some (continues old i local x y closed)
 | _,_,_,_=>None end.
Theorem retained_command read inspect id state f p x y r :
 read id=Some f -> f p x y=Some r -> inspect state=Some (latest r) ->
 single r=true ->
 registrationCall read (id,(Offset p,(Offset x,(Offset y,tt))))=Some false ->
 mergeCall inspect (state,(Offset (rowIndex r),(true,(Offset (previousCount r),
   (Offset (liveCount r),(sealed r,tt))))))=Some true /\
 splitCommand r=false /\ absent r=false /\ previousCount r=1 /\ liveCount r=1 /\
 siblings (latest r)=false /\ closedMode (latest r)=sealed r.
Proof.
 intros R K V L. unfold registrationCall,mergeCall. rewrite R,K,L,V.
 intro H. injection H as E. split.
 - unfold splitAt in E. destruct (orb (splitCommand r) (absent r));[discriminate|]. destruct (continues _ _ _ _ _ _);[reflexivity|discriminate].
 - apply merge_iff in E. tauto.
Qed.

Record Window := window { captured:nat; width:nat; hasItems:bool; closed:bool }.
Definition available (s:Window) (doc:list Item) i :=
 let p:=firstn i doc in let body:=selectSpan doc i (width s) in
 let suffix:=skipn (i+width s) doc in
 canReplace (length doc) i (captured s) (width s)
  (if hasItems s then permitItems (closed s) p body suffix else true).
Definition admissionCall (read:Lookup F_UndoHistory_State_canReplace 0 Window)
 (documents:Lookup F_UndoHistory_State_canReplace 1 (list Item))
 (args:Args F_UndoHistory_State_canReplace) :=
 let '(self,(d,(r,_))):=args in
 match read self,documents d,r with
 | Some s,Some doc,Offset i=>Some (available s doc i)
 | _,_,_=>None end.
Theorem closed_guard read docs self id count pre body post :
 read self=Some (window count (length body) true true) ->
 docs id=Some (pre++body++post) ->
 admissionCall read docs (self,(id,(Offset (length pre),tt)))=Some true ->
 body<>[] /\ bounded pre post body.
Proof.
 intros S D. unfold admissionCall. rewrite S,D. intro H. injection H as H.
 unfold available in H. apply bounds_ok in H as [_ [_ [_ H]]].
 cbn [hasItems closed width] in H. unfold selectSpan in H.
 rewrite read_prefix,read_after,read_prefix,<-length_app,(app_assoc pre body post),read_after in H.
 apply no_partial_lists,H.
Qed.

(* The projection is captured before the caller edits the live document.
   The cursor, visited bit and paired projection ID are native arguments.
   The value projection below forgets only command metadata. *)
Section Typed.
Variable A:Type.
Definition Real:=@State A (@Cmd A).
Definition Spec:=@State A (@Doc A).
Definition projectionCall
 (read:Lookup F_UndoHistory_projection 0 (nat*Real))
 (rows:Lookup F_UndoHistory_projection 1 (list Group))
 (a:Args F_UndoHistory_projection) :=
 let '(self,(id,(_,(visited,_)))):=a in
 match read self,rows id with
 | Some (cap,s),Some (g::others)=>
   if visited then Some (firstn cap (storeAll (now s) (g::others)::back s),@nil (@Cmd A))
   else Some ([],[])
 | _,_=>None end.
Theorem issued read rows self id cursor projection cap (s:Real) q :
 read self=Some (cap,s) -> rows id=Some (windows q Old Final 0) ->
 transition (now s) q ->
 projectionCall read rows (self,(id,(cursor,(true,(projection,tt)))))=
 Some (back (record cap s q),future (record cap s q)).
Proof.
 intros R G [_ [N _]]. unfold projectionCall. rewrite R,G.
 unfold record. cbn [back future]. destruct (windows _ _ _ _);[contradiction|reflexivity].
Qed.
Record Ready := prepared {
 undoCapacity:nat; redoCapacity:nat; undoStack:list (@Cmd A); redoStack:list (@Cmd A);
 permitted:Span A->nat->bool
}.
Definition stepCall (owners:Lookup F_UndoHistory_step 0 Ready)
                    (hosts:Lookup F_UndoHistory_step 1 (list A))
                    (a:Args F_UndoHistory_step) :=
 let '(self,(edit,(isRedo,_))):=a in
 match owners self,hosts edit with
 | Some h,Some doc=>
   let src:=if isRedo then redoStack h else undoStack h in
   let dst:=if isRedo then undoStack h else redoStack h in
   let '(ok,d,rest,moved):=SeriesProgram.dispatch doc (permitted h) src dst in
   let result:=if ok then firstn (if isRedo then undoCapacity h else redoCapacity h) moved else moved in
   Some (ok,if isRedo then historyAt d result rest else historyAt d rest result)
 | _,_=>None end.
Theorem failure owners hosts self edit (dir:bool) cap limit doc check xs tail dst :
 owners self=Some (if dir then prepared cap limit dst (xs::tail) check
                   else prepared cap limit (xs::tail) dst check) ->
 hosts edit=Some doc -> orderedParts (length doc) 0 0 xs check=false ->
 stepCall owners hosts (self,(edit,(dir,tt)))=
 Some (false,if dir then historyAt doc dst (xs::tail) else historyAt doc (xs::tail) dst).
Proof.
 intros S D E. unfold stepCall. rewrite S,D. destruct dir;
 cbn [permitted undoStack redoStack];now rewrite rejected_atomic by assumption.
Qed.
Theorem forward owners hosts self edit (dir:bool) cap limit doc check xs tail dst :
 owners self=Some (if dir then prepared cap limit dst (xs::tail) check
                   else prepared cap limit (xs::tail) dst check) ->
 hosts edit=Some doc -> xs<>[] -> orderedParts (length doc) 0 0 xs check=true ->
 let d:=replayParts xs doc in
 let moved:=firstn (if dir then cap else limit) (captureInverse 0 0 xs doc::dst) in
 stepCall owners hosts (self,(edit,(dir,tt)))=
 Some (true,if dir then historyAt d moved tail else historyAt d tail moved) /\
 roundTrip doc xs.
Proof.
 intros S D N E d moved. split;[|exact (proj1 (every_accepted doc xs check E))].
 unfold Cmd,Doc in *. unfold stepCall. rewrite S,D. destruct dir;cbn [permitted undoStack redoStack];
 now rewrite (proj1 (@successful_inverse A doc xs check tail dst N E)).
Qed.
End Typed.
Print Assumptions retained_command.
Print Assumptions closed_guard.
Print Assumptions issued.
Print Assumptions failure.
Print Assumptions forward.

(* Full list snapshots are produced from the actual source handle and
   cursor offsets. The target list and live items are read independently.
   Metadata and cache handling are covered by the separate entry routes. *)
Definition listCapture
 (docs:Lookup F_UndoHistory_State_capture 0 (list Item))
 (args:Args F_UndoHistory_State_capture) :=
 let '(doc,(rank,(a,(p,(n,(m,(seal,_))))))):=args in
 match docs doc,rank,a,p,n,m with
 | Some content,Offset i,Offset x,Offset y,Offset width,Offset count=>
    Some (storeSpan content (group i width count),seal,x,y)
 | _,_,_,_,_,_=>None end.
Definition listRestore
 (entries:Lookup F_UndoHistory_State_restore 0 (Span Item*bool*nat*nat))
 (docs:Lookup F_UndoHistory_State_restore 1 (list Item))
 (args:Args F_UndoHistory_State_restore) :=
 let '(self,(id,_)):=args in
 match entries self,docs id with
 | Some (s,sealed,_,_),Some d=>
    let i:=rank s in let n:=replacing s in
    let live:=selectSpan d i n in
    Some (firstn i d++rebuild sealed (prior s) live++skipn (i+n) d)
 | _,_=>None end.
Theorem capture_restore src get dest oldId snap newId p a l saved live r seal :
 src oldId=Some (l++saved++r) -> dest newId=Some (l++live++r) ->
 permitItems seal l saved r=true -> permitItems seal l live r=true ->
 (seal=false -> host saved=host live) ->
 get snap=listCapture src (oldId,(Offset (length l),(Offset a,(Offset p,
            (Offset (length saved),(Offset (length live),(seal,tt))))))) ->
 listRestore get dest (snap,(newId,tt))=Some (l++saved++r).
Proof.
 intros S D P Q H K. unfold listRestore. rewrite K,D. unfold listCapture.
 rewrite S. cbn [storeSpan rank replacing prior left beforeCount afterCount].
 unfold selectSpan. rewrite !read_after,!read_prefix,<-length_app,(app_assoc l live r),read_after.
 now rewrite (proj1 (@restored_members seal l saved r l live r P Q H)).
Qed.

(* A lookup which fails to produce a receipt is distinct from a live
   receipt carrying a negative sentinel. Both lie outside the positive
   record domain. Absorbing failure of the retained map is represented
   by Some None. *)
Definition cutCall {A}
 (maps:Lookup F_UndoHistory_StepRanges_record 0 (option (list (option A))))
 (changes:Lookup F_UndoHistory_StepRanges_record 1 (nat*nat*nat))
 (a:Args F_UndoHistory_StepRanges_record) :=
 let '(self,(id,(size,_))):=a in
 match maps self,changes id,size with
 | Some m,Some (pos,n,k),Offset endSize=>Some (recordCut m pos n k endSize)
 | _,_,_=>None end.
Theorem call_preserves {A:Type} maps changes self id (l x y r:list A) xs :
 maps self=Some (Some xs) -> changes id=Some (length l,length x,length y) ->
 denotes xs (l++x++r) ->
 exists kept,cutCall maps changes (self,(id,(Offset (length (l++y++r)),tt)))=Some (Some kept)
             /\ denotes kept (l++y++r).
Proof.
 intros R Q D. unfold cutCall. rewrite R,Q.
 destruct (record_exact xs l x y r D) as [kept [E F]].
 exists kept. now rewrite E.
Qed.
Definition replayCall
 (state:Lookup F_UndoHistory_StepRanges_replay 0 (nat*nat*list Survivor))
 (origins:Lookup F_UndoHistory_StepRanges_replay 1 Text)
 (docs:Lookup F_UndoHistory_StepRanges_replay 3 Text)
 (args:Args F_UndoHistory_StepRanges_replay) :=
 let '(self,(id,(width,(doc,(fwd,_))))):=args in
 match state self,origins id,width,docs doc with
 | Some (n,m,kept),Some text,Offset live,Some target=>
   if replayDenied true fwd n m live (length target) then Some (false,text)
   else Some (true,replayRuns fwd target text n m 0 0 kept)
 | _,_,_,_=>None end.
Theorem replay_bound state origins docs self id doc q direction :
 state self=Some (length (units false q),length (units true q),runs 0 0 q) ->
 origins id=Some (units (negb direction) q) -> docs doc=Some (units direction q) ->
 replayCall state origins docs (self,(id,(Offset (length (units (negb direction) q)),
            (doc,(direction,tt)))))=Some (true,units direction q).
Proof.
 intros R K D. unfold replayCall. rewrite R,K,D.
 destruct (MergedRanges.both_directions q direction) as [L H]. now rewrite L,H.
Qed.
Print Assumptions capture_restore.
Print Assumptions call_preserves.
Print Assumptions replay_bound.

(* foldProjection after its overlap, ownership and document checks.
   The temporary takes the live union. The old input is restored there
   relative to the left edge, never at its global document rank. *)
Section Widen.
Variable A:Type.
Definition foldCall (owners:Lookup F_UndoHistory_foldProjection 0 (list A*Span A))
                    (a:Args F_UndoHistory_foldProjection) :=
 let '(self,(first,(count,(next,_)))) :=a in
 match owners self,first,count,next with
 | Some (live,old),Offset i,Offset n,Offset m=>
   let extent:=RefHistoryProgram.seed i n (rank old) (replacing old) in
   let start:=lo extent in let total:=hi extent-start in
   let temp:=selectSpan live start total in
   let part:=span (rank old-start) (prior old) (replacing old) in
   let rebuilt:=replayParts [part] temp in
   Some (span start (selectSpan rebuilt 0 (length rebuilt)) (m+(total-n)))
 | _,_,_,_=>None end.
Lemma minimum_gap a b : Nat.min a (a+b)=a.
Proof. induction a;cbn;congruence. Qed.
Theorem fold_from_call read self pre left saved mid right suffix width sealed :
 read self=Some (pre++(left++mid++right)++suffix,
              span (length pre+length left) saved (length mid)) ->
 foldCall read (self,(Offset (length pre),(Offset (length (left++mid++right)),
                  (Offset width,(sealed,tt)))))=
 Some (span (length pre) (left++saved++right) width).
Proof.
 intro R. unfold foldCall. rewrite R.
 cbn [rank prior replacing RefHistoryProgram.seed hi lo]. rewrite minimum_gap.
 assert (M:length pre+length left+length mid<=length pre+length (left++mid++right)).
 { rewrite !length_app,!assoc. apply Rank.plus_left. }
 rewrite (Balance.max_reverse M),!Operations.sub_plus.
 assert (Z:forall n,n-n=0) by (intro n;induction n;cbn;auto).
 rewrite Z,<-plus_n_O. unfold selectSpan.
 rewrite read_after,read_prefix. f_equal. exact (@local_rebuild A (length pre) left saved mid right width).
Qed.
End Widen.
Print Assumptions fold_from_call.
