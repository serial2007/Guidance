(* Checkpoint replay. C++ uses the back of a QList as the newest
   command. Here the head of each list has that role. An unavailable
   receiver or a narrowing outside the int domain is left unresolved,
   not interpreted as an unsuccessful call. The version transition is
   observed at restore/transfer, after the earlier projection and flush
   callbacks. A fresh native call can change these observations. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering Schedule Kernel Native NativeEdit
  StringEditor Damage IndexedRows DirectUpdate Transfer ReplayProgram Restriction Rank
  Balance GrantProgram Grants Middle Lifetime TerminalEdit NativeEntries
  UnifiedEdit SourceCallProgram HistoryEntryProgram.
Set Implicit Arguments.

(* Object interpretation belongs to the heap, not to the argument tuple.
   Indexing the generated signature also distinguishes the several native
   reference types which name a Version. *)
Fixpoint slot (ts:list Kind) (i:nat) : Set :=
  match ts,i with
  | t::_,0=>interpretation t
  | _::rest,S n=>slot rest n
  | [],_=>Datatypes.unit
  end.
Definition Lookup e i (T:Type) := slot (signature e) i -> option T.

(* An actual restore always grants exactly the whole previous string.
   Neither a caller-provided grant nor a diff is needed, even when both
   texts coincide or contain a hidden metadata footer. *)
Lemma whole_proposal s t : proposeOne s t 0 (length s)=Some t.
Proof.
  pose proof (single_positive [] s t []) as H.
  cbn [app length Nat.add] in H. rewrite !nil_tail in H.
  exact (H (start_ok _) (end_ok _)).
Qed.
Definition sameTicket (a b:Ticket) :=
  andb (Nat.eqb (fst a) (fst b)) (Nat.eqb (snd a) (snd b)).
Lemma ticket_exact a b : sameTicket a b=true <-> a=b.
Proof.
  unfold sameTicket. split.
  - intro H. apply Damage.andb_iff in H. destruct H as [L R].
    apply eqb_true in L,R. destruct a,b. cbn [fst snd] in L,R. now subst.
  - intro H. subst. now rewrite !self_equal.
Qed.
Definition unchanged t a b := andb (sameTicket t a) (sameTicket t b).
Lemma version_tickets t a b :
  checkBoth t a b true true true=unchanged t a b.
Proof.
  assert (E:checkBoth t a b true true true=true <-> unchanged t a b=true).
  { unfold unchanged. split.
    - intro H. apply exact_tickets in H. apply Damage.andb_iff. split; apply ticket_exact; tauto.
    - intro H. apply Damage.andb_iff in H. destruct H as [L R].
      apply ticket_exact in L,R. apply exact_tickets. auto. }
  destruct (checkBoth _ _ _ _ _ _), (unchanged _ _ _); intuition discriminate.
Qed.
Lemma whole_receipt old out :
  reconcileRequired old out [(0,length out)]=false.
Proof. unfold reconcileRequired,coversOutput. now rewrite !self_equal. Qed.
Theorem version_exact t a b old target :
  versionCommit t a b old target =
    if unchanged t a b then Some target else None.
Proof.
  unfold versionCommit. rewrite whole_proposal,version_tickets.
  rewrite whole_receipt,exact_string.
  destruct target, (unchanged t a b);reflexivity.
Qed.
Print Assumptions version_exact.

Record Issue := issueAt { issued:Ticket; atAssembly:Ticket; atPublish:Ticket }.
Record VersionRead := versionRead { previous:FileVersion; times:Issue }.
Definition restoreCall width
    (docs:Lookup F_SourceEdit_Edit_restore 0 VersionRead)
    (versions:Lookup F_SourceEdit_Edit_restore 1 FileVersion)
    (a:Args F_SourceEdit_Edit_restore) :=
  let '(d,(v,_)):=a in
  match docs d,versions v with
  | Some doc,Some target=>
    let t:=times doc in
    restoreVersion width (issued t) (atAssembly t) (atPublish t) (previous doc) target
  | _,_=>None
  end.
Theorem restore_from_call width docs versions (a:Args F_SourceEdit_Edit_restore) :
  restoreCall width docs versions a=
  let '(d,(v,_)):=a in
  match docs d,versions v with
  | Some doc,Some target=>
    let t:=times doc in
    if andb (Nat.leb (size (spellingOf (previous doc))) width)
            (Nat.leb (size (spellingOf target)) width) then
      Some (if unchanged (issued t) (atAssembly t) (atPublish t) then Some target else None)
    else None
  | _,_=>None
  end.
Proof.
  destruct a as [d [v []]]. unfold restoreCall. destruct (docs d), (versions v);
    try reflexivity. unfold restoreVersion. now rewrite version_exact.
Qed.
Print Assumptions restore_from_call.

(* The implementation discards one oldest entry per iteration. Its
   independent contract keeps the most recent cap entries. *)
Lemma remove_length {A} (x:A) xs :
  length (removeOldest (x::xs))=length xs.
Proof.
  revert x. induction xs as [|y ys IH];intro x;[reflexivity|].
  change (S (length (removeOldest (y::ys)))=S (length ys)). now rewrite IH.
Qed.
Lemma keep_newest {A} cap (x:A) xs :
  cap<=length xs -> firstn cap (removeOldest (x::xs))=firstn cap (x::xs).
Proof.
  revert x xs. induction cap as [|k IH];intros x [|y ys] H;
    try reflexivity;try solve [inversion H].
  change (x::firstn k (removeOldest (y::ys))=x::firstn k (y::ys)).
  now rewrite (IH _ _ (le_S_n _ _ H)).
Qed.
Lemma all_recent {A} cap (xs:list A) :
  length xs<=cap -> firstn cap xs=xs.
Proof.
  revert xs. induction cap as [|cap IH];intros [|x xs] H;
    try reflexivity;try solve [inversion H].
  cbn [firstn]. now rewrite (IH _ (le_S_n _ _ H)).
Qed.
Lemma native_cap {A} cap (xs:list A) :
  reduceStack (length xs) cap xs=firstn cap xs.
Proof.
  remember (length xs) as fuel eqn:E. revert xs E.
  induction fuel as [|k IH];intros [|x xs] E;try discriminate.
  - now destruct cap.
  - cbn [reduceStack]. destruct (Nat.ltb cap _) eqn:B.
    + injection E as E. rewrite (IH _ (eq_trans E (eq_sym (remove_length x xs)))).
      apply keep_newest. apply le_bool in B. now apply le_S_n.
    + symmetry. apply all_recent, le_bool, less_true, B.
Qed.
Definition recent {A} undo redo (h:Stacks A) :=
  (firstn undo (fst h),firstn redo (snd h)).
Theorem limits_exact {A} undo redo (h:Stacks A) :
  setLimits undo redo h=recent undo redo h.
Proof. unfold setLimits,recent. now rewrite !native_cap. Qed.
Lemma limit_twice {A} cap (xs:list A) : firstn cap (firstn cap xs)=firstn cap xs.
Proof.
  revert xs. induction cap;intros [|x xs];try reflexivity.
  cbn [firstn]. now rewrite IHcap.
Qed.
Theorem refresh_preserves_stacks {A} undo redo (h:Stacks A) :
  setLimits undo redo (setLimits undo redo h)=setLimits undo redo h.
Proof.
  rewrite !limits_exact. unfold recent. cbn [fst snd]. now rewrite !limit_twice.
Qed.
Print Assumptions limits_exact.
Print Assumptions refresh_preserves_stacks.

Definition setLimitsCall (find:Lookup F_UndoHistory_setLimits 0 (Stacks Bookmark))
                         (a:Args F_UndoHistory_setLimits) :=
  let '(self,(undo,(redo,_))):=a in
  match find self with
  | None=>None
  | Some h=>Some (setLimits (nonnegative undo) (nonnegative redo) h)
  end.
Theorem limits_from_call find (a:Args F_UndoHistory_setLimits) :
  setLimitsCall find a=
  let '(self,(undo,(redo,_))):=a in
  match find self with
  | None=>None
  | Some (past,future)=>Some (firstn (nonnegative undo) past,firstn (nonnegative redo) future)
  end.
Proof.
  destruct a as [self [undo [redo []]]]. unfold setLimitsCall.
  destruct (find self) as [[past future]|];[now rewrite limits_exact|reflexivity].
Qed.

Lemma checkpoint_exact cap redo h v a p :
  checkpoint cap (setLimits cap redo h) v a p =
    (firstn cap (bookmark v a p::fst h),[]).
Proof.
  rewrite limits_exact. unfold checkpoint,recent. cbn [fst].
  destruct cap as [|cap];[reflexivity|].
  set (x:=bookmark v a p). set (xs:=fst h).
  assert (rule:forall (ys:list Bookmark),
      (if Nat.ltb (S cap) (length (x::firstn (S cap) ys))
       then removeOldest (x::firstn (S cap) ys) else x::firstn (S cap) ys)=
      firstn (S cap) (x::ys)).
  { intro ys. generalize x ys. clear x xs. induction cap as [|n IH];intros y [|z zs];
      try reflexivity.
    - cbn [firstn length Nat.ltb Nat.leb] in IH|-*.
      specialize (IH z zs).
      match type of IH with (if ?q then _ else _)=_ => destruct q end.
      + change (y::removeOldest (z::firstn (S n) zs)=y::z::firstn n zs). f_equal. exact IH.
      + f_equal. exact IH. }
  rewrite rule. reflexivity.
Qed.
Record Limits := limits { backlog:nat; ahead:nat }.
Record StoredHistory := storeHistory { budget:Limits; commands:Stacks Bookmark }.
Definition installedBooks b := setLimits (backlog (budget b)) (ahead (budget b)) (commands b).
Definition checkpointCall (find:Lookup F_UndoHistory_checkpoint 0 StoredHistory)
    (lookupVersion:Lookup F_UndoHistory_checkpoint 1 FileVersion)
    (a:Args F_UndoHistory_checkpoint) :=
  let '(self,(version,(c,_))):=a in
  match find self,lookupVersion version with
  | Some b,Some v=>Some (checkpoint (backlog (budget b)) (installedBooks b) v
                                  (cursorAnchor c) (cursorPoint c))
  | _,_=>None
  end.
Theorem checkpoint_from_call find lookupVersion (a:Args F_UndoHistory_checkpoint) :
  checkpointCall find lookupVersion a=
  let '(self,(version,(c,_))):=a in
  match find self,lookupVersion version with
  | Some b,Some v=>
      Some (firstn (backlog (budget b))
              (bookmark v (cursorAnchor c) (cursorPoint c)::fst (commands b)),[])
  | _,_=>None
  end.
Proof.
  destruct a as [self [v [c []]]]. unfold checkpointCall, installedBooks.
  destruct (find self), (lookupVersion v);try reflexivity. now rewrite checkpoint_exact.
Qed.
Print Assumptions checkpoint_from_call.

(* A missing Edit* must not be silently treated as a different live
   document. In C++ the host is first read after the three short-circuit
   tests. None there records a dereference outside this translation. *)
Record Context := contextAt {
  history:StoredHistory; current:Bookmark; busy:bool; resizing:bool;
  boundDocument:Argument; clock:Issue
}.
Definition argumentEq (x y:Argument) :=
  match x,y with
  | Negative a,Negative b | Offset a,Offset b=>Nat.eqb a b
  | _,_=>false
  end.
Definition differentHost ctx (host:option Argument) :=
  match host with Some doc=>Some (negb (argumentEq (boundDocument ctx) doc)) | None=>None end.
Definition runBooks width ctx host forward :=
  let b:=history ctx in let t:=clock ctx in
  bookStep width (issued t) (atAssembly t) (atPublish t)
    (busy ctx) (resizing ctx) (differentHost ctx host) (backlog (budget b)) (ahead (budget b))
    (current ctx) (installedBooks b) forward.
Definition stepCall width (find:Lookup F_UndoHistory_step 0 Context)
    (hosts:Lookup F_UndoHistory_step 1 Argument) (a:Args F_UndoHistory_step) :=
  let '(self,(edit,(forward,_))):=a in
  match find self with
  | None=>None
  | Some ctx=>Some (runBooks width ctx (hosts edit) forward)
  end.

(* Specification on ordered endpoints. A failure describes the writes of
   this call only, not the effects of another publication observed by it. *)
Definition expectedStep width t busy resize different undo redo active
                        (h:Stacks Bookmark) (forward:bool) :=
  let src:=if forward then snd h else fst h in
  let dst:=if forward then fst h else snd h in
  match src with
  | []=>(Refused,h)
  | target::rest=>
    if orb busy resize then (Refused,h) else
    match different with
    | None=>(UnknownHost,h)
    | Some true=>(Refused,h)
    | Some false=>
      if andb (Nat.leb (size (spellingOf (saved active))) width)
              (Nat.leb (size (spellingOf (saved target))) width)
      then if unchanged (issued t) (atAssembly t) (atPublish t)
           then (Applied target,if forward then (firstn undo (active::dst),firstn redo rest)
                                else (firstn undo rest,firstn redo (active::dst)))
           else (Refused,h)
      else (WiderReceipt,h)
    end
  end.
Theorem step_exact width t locked resize different undo redo active h forward :
  bookStep width (issued t) (atAssembly t) (atPublish t) locked resize different undo redo active h forward =
  expectedStep width t locked resize different undo redo active h forward.
Proof.
  unfold bookStep, expectedStep, sides, stepGate,checkedGate. cbn [fst snd].
  destruct (if forward then snd h else fst h) as [|target rest].
  - now destruct locked,resize.
  - destruct locked,resize;try reflexivity. destruct different as [[]|];try reflexivity.
    cbn [orb stackEmpty nativeTransfer historyStep negb andb].
    unfold swapVersion. rewrite version_exact. unfold fitsReceipt.
    destruct (andb (Nat.leb _ _) _);[|reflexivity].
    destruct (unchanged _ _ _);[|reflexivity].
    rewrite limits_exact. destruct forward,active,target;reflexivity.
Qed.
Definition expectedBooks width ctx host forward :=
  let b:=history ctx in let bound:=budget b in
  expectedStep width (clock ctx) (busy ctx) (resizing ctx) (differentHost ctx host)
    (backlog bound) (ahead bound) (current ctx)
    (recent (backlog bound) (ahead bound) (commands b)) forward.
Lemma run_exact width ctx host forward :
  runBooks width ctx host forward=expectedBooks width ctx host forward.
Proof. unfold runBooks,installedBooks,expectedBooks. now rewrite step_exact,limits_exact. Qed.
Theorem step_from_call width find hosts (a:Args F_UndoHistory_step) :
  stepCall width find hosts a=
  let '(self,(edit,(forward,_))):=a in
  match find self with
  | None=>None
  | Some ctx=>Some (expectedBooks width ctx (hosts edit) forward)
  end.
Proof.
  destruct a as [self [edit [forward []]]]. unfold stepCall.
  destruct (find self);[now rewrite run_exact|reflexivity].
Qed.
Print Assumptions step_from_call.

(* Only logical versions participate in this projection. The cursor is
   the directed pair sent to refreshBody, clamped to the independently
   observed display extent. The full cache and root are compared above.
   A checkpoint carries no QTextCharFormat or IME composition. *)
Definition viewOf (last:FileVersion->nat) b :=
  let '(a,p):=refreshed (last (saved b)) b in
  snapshot (spellingOf (saved b)) (attention a p []).
Definition projectedBooks last clipboard active (h:Stacks Bookmark) :=
  document (viewOf last active) (map (viewOf last) (fst h))
           (map (viewOf last) (snd h)) clipboard None.
Definition boundDocumentHistory undo redo d :=
  document (currentEnd d) (firstn undo (undoStack d))
           (firstn redo (redoStack d)) (clip d) (composition d).
Definition boundedMachine undo redo m :=
  machine (boundDocumentHistory undo redo (logic m)) (lexicon m) (installed m).
Definition historyRequest (forward:bool) := if forward then StepForward else StepBack.
Lemma map_prefix {A B} (f:A->B) cap (xs:list A) :
  firstn cap (map f xs)=map f (firstn cap xs).
Proof.
  revert xs. induction cap; intros [|x xs];try reflexivity.
  cbn [map firstn]. now rewrite IHcap.
Qed.
Lemma projected_transfer limit last clipboard undo redo active target rest other forward :
  let before:=projectedBooks last clipboard active (sides forward (target::rest,other)) in
  let after:=projectedBooks last clipboard target
               (recent undo redo (sides forward (rest,active::other))) in
  boundDocumentHistory undo redo (send limit before (historyRequest forward))=after.
Proof.
  destruct forward; unfold projectedBooks,boundDocumentHistory,recent,sides,historyRequest;
    cbn [fst snd send map undoStack redoStack clip composition currentEnd];
    rewrite map_prefix; destruct undo,redo; cbn [firstn]; now rewrite ?map_prefix.
Qed.
(* The incremental side consumes the actual installed checkpoint and
   transferred stacks. The independent reference reads the pre-state. *)
Definition replayMachine broken cfg m installedVersion :=
  let atoms:=relex broken (physical (inputUnits installedVersion)) (lexicon m) in
  machine installedVersion atoms
    (update paintRow keyEq cfg (liveKeys cfg atoms) (installed m)).
Lemma replay_requested broken cfg limit undo redo m request :
  replayMachine broken cfg m (boundDocumentHistory undo redo (send limit (logic m) request))=
  boundedMachine undo redo (applyRequest broken cfg limit m request).
Proof.
  unfold replayMachine,applyRequest,advance,boundedMachine.
  rewrite implemented_request. reflexivity.
Qed.
Definition replayFrame broken cfg limit p small fixed extras undo redo before forward after :=
  let m:=initial broken cfg before in
  let e:=historyRequest forward in
  let next:=replayMachine broken cfg m after in
  let expected:=boundDocumentHistory undo redo (send limit before e) in
  let old:=F broken cfg before in let target:=F broken cfg expected in
  logic next=expected /\ invariant broken cfg next /\
  applyOne old (publish (projection next) small fixed extras) p (reference old p)=
    reference target p /\
  (reference old p<>reference target p ->
     written (request small fixed old (projection next)) extras p=true).
Lemma transfer_frame broken cfg limit p small fixed extras undo redo before forward :
  replayFrame broken cfg limit p small fixed extras undo redo before forward
    (boundDocumentHistory undo redo (send limit before (historyRequest forward))).
Proof.
  pose proof (@request_frame broken cfg limit (initial broken cfg before) (historyRequest forward)
               p small fixed extras (initialized _ _ _)) as H.
  destruct H as [L [I [A W]]].
  unfold replayFrame. cbn zeta.
  pose proof (replay_requested broken cfg limit undo redo (initial broken cfg before)
               (historyRequest forward)) as E.
  cbn [logic initial] in E. rewrite E.
  split;[|split;[exact I|split;[exact A|exact W]]].
  unfold boundedMachine. cbn [logic]. now rewrite L.
Qed.

(* All inputs are classified. In particular, an unhandled dereference
   or an int narrowing cannot be discharged as an ordinary refusal. *)
Definition stepObservation broken cfg limit p small fixed extras last clipboard
    width (different:option bool) undo redo active h forward (outcome:StepEffect*Stacks Bookmark) :=
  let '(effect,stacks):=outcome in
  match effect with
  | Refused=>stacks=h
  | UnknownHost=>different=None
  | WiderReceipt=>exists target rest, fst (sides forward h)=target::rest /\
                      fitsReceipt width (saved active) (saved target)=false
  | Applied target=>
      replayFrame broken cfg limit p small fixed extras undo redo
        (projectedBooks last clipboard active h) forward
        (projectedBooks last clipboard target stacks)
  end.
Theorem checkpoint_frame broken cfg limit p small fixed extras last clipboard
    width t locked resize different undo redo active h forward :
  stepObservation broken cfg limit p small fixed extras last clipboard
    width different undo redo active h forward
    (bookStep width (issued t) (atAssembly t) (atPublish t) locked resize different
              undo redo active h forward).
Proof.
  rewrite step_exact. unfold expectedStep. destruct h as [past future].
  destruct forward;cbn [fst snd];[destruct future as [|target rest]|destruct past as [|target rest]];
    try reflexivity; destruct (orb locked resize);try reflexivity;
    destruct different as [[]|];try reflexivity;
    destruct (andb (Nat.leb _ _) _) eqn:B.
  - destruct (unchanged _ _ _);[|reflexivity].
    pose proof (projected_transfer limit last clipboard undo redo active target rest past true) as E.
    pose proof (transfer_frame broken cfg limit p small fixed extras undo redo
                  (projectedBooks last clipboard active (past,target::rest)) true) as H.
    cbn zeta in E. unfold sides in E. cbn [fst snd] in E. now rewrite E in H.
  - exists target, rest. split;[reflexivity|exact B].
  - destruct (unchanged _ _ _);[|reflexivity].
    pose proof (projected_transfer limit last clipboard undo redo active target rest future false) as E.
    pose proof (transfer_frame broken cfg limit p small fixed extras undo redo
                  (projectedBooks last clipboard active (target::rest,future)) false) as H.
    cbn zeta in E. unfold sides in E. cbn [fst snd] in E. now rewrite E in H.
  - exists target, rest. split;[reflexivity|exact B].
Qed.
Print Assumptions checkpoint_frame.

Definition observationAt broken cfg limit p small fixed extras last clipboard width ctx host forward :=
  let b:=history ctx in let caps:=budget b in
  stepObservation broken cfg limit p small fixed extras last clipboard
    width (differentHost ctx host) (backlog caps) (ahead caps)
    (current ctx) (installedBooks b) forward.
Theorem step_frame_from_call broken cfg limit p small fixed extras last clipboard
    width find hosts (a:Args F_UndoHistory_step) :
  let '(self,(edit,(forward,_))):=a in
  match find self with
  | None=>stepCall width find hosts a=None
  | Some ctx=>exists result, stepCall width find hosts a=Some result /\
     observationAt broken cfg limit p small fixed extras last clipboard width ctx (hosts edit) forward result
  end.
Proof.
  destruct a as [self [edit [k []]]]. unfold stepCall.
  destruct (find self);[|reflexivity]. eexists. split;[reflexivity|apply checkpoint_frame].
Qed.
Print Assumptions step_frame_from_call.

Lemma same_time t : unchanged t t t=true.
Proof. unfold unchanged. rewrite (proj2 (ticket_exact t t) eq_refl). reflexivity. Qed.
Lemma receipt_symmetric width a b : fitsReceipt width a b=fitsReceipt width b a.
Proof.
  unfold fitsReceipt. destruct (Nat.leb (size (spellingOf a)) _),
    (Nat.leb (size (spellingOf b)) _);reflexivity.
Qed.
(* A checkpoint survives a round trip even when the two versions
   have identical source text but different caches or tree roots. *)
Theorem checkpoint_roundtrip width t u active target past future undo redo :
  let initial:=(target::firstn undo past,firstn redo future) in
  let back:=bookStep width t t t false false (Some false) (S undo) (S redo) active initial false in
  if fitsReceipt width (saved active) (saved target) then
    back=(Applied target,(firstn undo past,active::firstn redo future)) /\
    bookStep width u u u false false (Some false) (S undo) (S redo) target (snd back) true=
      (Applied active,initial)
  else back=(WiderReceipt,initial).
Proof.
  cbn zeta.
  rewrite (@step_exact width (issueAt t t t)), (@step_exact width (issueAt u u u)).
  unfold expectedStep. cbn [issued atAssembly atPublish]. rewrite !same_time.
  cbn [fst snd orb].
  fold (fitsReceipt width (saved active) (saved target)).
  destruct (fitsReceipt width (saved active) (saved target)) eqn:H;[|reflexivity].
  assert (keep:forall n (xs:list Bookmark), firstn (S n) (firstn n xs)=firstn n xs).
  { induction n; intros [|x xs]; try reflexivity.
    change (x::firstn (S n) (firstn n xs)=x::firstn n xs). now rewrite IHn. }
  rewrite !keep.
  assert (push:forall n x (xs:list Bookmark),firstn (S n) (x::firstn n xs)=x::firstn n xs).
  { intros. cbn [firstn]. now rewrite limit_twice. }
  rewrite !push.
  split; [reflexivity|].
  cbn [fst snd].
  fold (fitsReceipt width (saved target) (saved active)).
  rewrite (receipt_symmetric width (saved target)), H, !keep.
  change ((Applied active,(target::firstn undo (firstn undo past),firstn redo future))=
          (Applied active,(target::firstn undo past,firstn redo future))).
  now rewrite limit_twice.
Qed.
Print Assumptions checkpoint_roundtrip.

(* ReadingEdit can return false after committing the active reading.
   The subsequent mode query is the observation AFTER finish(true).
   It must not be replaced by the mode at entry. *)
Record Overlay := overlay {
  targets:list Cursor; undoAvailable:bool; redoAvailable:bool
}.
Definition localHistory o forward :=
  readingCall (negb (stackEmpty (targets o))) (undoAvailable o) (redoAvailable o) forward.
Definition wantedReading o (forward:bool) :=
  match targets o with
  | []=>NoReading
  | _::_=>if (if forward then redoAvailable o else undoAvailable o)
          then OverlayStep forward else FinishReading
  end.
Lemma local_exact o forward : localHistory o forward=wantedReading o forward.
Proof. unfold localHistory,wantedReading. now destruct (targets o). Qed.
Definition readingStepCall (read:Lookup F_ReadingEdit_stepHistory 0 Overlay)
                           (a:Args F_ReadingEdit_stepHistory) :=
  let '(self,(forward,_)):=a in
  match read self with None=>None | Some o=>Some (localHistory o forward) end.
Theorem reading_from_call read (a:Args F_ReadingEdit_stepHistory) :
  readingStepCall read a=
  let '(self,(forward,_)):=a in
  match read self with None=>None | Some o=>Some (wantedReading o forward) end.
Proof.
  destruct a as [self [k []]]. unfold readingStepCall.
  destruct (read self);[now rewrite local_exact|reflexivity].
Qed.
Record EditorReads := editorReads {
  locked:bool; formulaPanel:bool; hidden:bool; reading:Overlay; sourceAfterReading:bool
}.
Definition dispatch r forward :=
  let o:=reading r in
  editorCall (locked r) (formulaPanel r) (hidden r)
    (negb (stackEmpty (targets o))) (undoAvailable o) (redoAvailable o)
    (sourceAfterReading r) forward.
Definition expectedRoute r forward :=
  if andb (negb (locked r)) (orb (negb (formulaPanel r)) (hidden r)) then
    match wantedReading (reading r) forward with
    | OverlayStep k=>ReadingOnly k
    | ack=>Pane (match ack with FinishReading=>true | _=>false end) (sourceAfterReading r) forward
    end
  else Blocked.
Definition editorStepCall (read:Lookup F_Editor_stepHistory 0 EditorReads)
                          (a:Args F_Editor_stepHistory) :=
  let '(self,(forward,_)):=a in
  match read self with None=>None | Some r=>Some (dispatch r forward) end.
Lemma dispatch_exact r forward : dispatch r forward=expectedRoute r forward.
Proof.
  unfold dispatch,editorCall,expectedRoute. rewrite <-local_exact. fold (localHistory (reading r) forward).
  now destruct (locked r), (formulaPanel r), (hidden r), (localHistory (reading r) forward).
Qed.
Theorem editor_from_call read (a:Args F_Editor_stepHistory) :
  editorStepCall read a=
  let '(self,(forward,_)):=a in
  match read self with None=>None | Some r=>Some (expectedRoute r forward) end.
Proof.
  destruct a as [self [k []]]. unfold editorStepCall.
  destruct (read self);[now rewrite dispatch_exact|reflexivity].
Qed.
Print Assumptions reading_from_call.
Print Assumptions editor_from_call.

(* The observations consumed by step are taken after beforeUndoRedo
   and readingAnchor. Do not ask a caller whether history will succeed.
   The after hook is observed only following a completed transfer. *)
Record PageReads := pageReads {
  beforeHook:bool; atStep:Context; pageDocument:option Argument; afterHook:bool
}.
Definition stepTrace r forward effect :=
  match effect with
  | Refused=>Some (pageTrace (beforeHook r) (afterHook r) forward false)
  | Applied _=>Some (pageTrace (beforeHook r) (afterHook r) forward true)
  | _=>None
  end.
Definition pageRun width r forward :=
  let result:=runBooks width (atStep r) (pageDocument r) forward in
  (result,stepTrace r forward (fst result)).
Definition pageCall width (read:Lookup F_WritingPage_stepWithCursor 0 PageReads)
                    (a:Args F_WritingPage_stepWithCursor) :=
  let '(self,(forward,_)):=a in
  match read self with None=>None | Some r=>Some (pageRun width r forward) end.
Definition expectedPage width r forward :=
  let start:=if beforeHook r then [BeforeUndoRedo] else [] in
  let call:=start++(ReadAnchor forward::[CallStep forward]) in
  let result:=expectedBooks width (atStep r) (pageDocument r) forward in
  (result,match fst result with
          | Applied _=>Some (call++(if afterHook r then (AfterUndoRedo::[RestoreAnchor])
                                    else [RestoreAnchor]))
          | Refused=>Some call
          | _=>None
          end).
Lemma page_exact width r forward : pageRun width r forward=expectedPage width r forward.
Proof.
  unfold pageRun, expectedPage. rewrite run_exact.
  unfold stepTrace.
  now destruct (fst (expectedBooks _ _ _ _)), (beforeHook r), (afterHook r).
Qed.
Theorem page_from_call width read (a:Args F_WritingPage_stepWithCursor) :
  pageCall width read a=
  let '(self,(forward,_)):=a in
  match read self with None=>None | Some r=>Some (expectedPage width r forward) end.
Proof.
  destruct a as [self [k []]]. unfold pageCall.
  destruct (read self);[now rewrite page_exact|reflexivity].
Qed.
Definition undoCall width (read:Lookup F_WritingPage_undoWithCursor 0 PageReads)
                    (a:Args F_WritingPage_undoWithCursor) :=
  pageCall width read (fst a,(pageUndo,tt)).
Definition redoCall width (read:Lookup F_WritingPage_redoWithCursor 0 PageReads)
                    (a:Args F_WritingPage_redoWithCursor) :=
  pageCall width read (fst a,(pageRedo,tt)).
Theorem undo_from_call width read (a:Args F_WritingPage_undoWithCursor) :
  undoCall width read a=
  match read (fst a) with None=>None | Some r=>Some (expectedPage width r false) end.
Proof. unfold undoCall. now rewrite page_from_call. Qed.
Theorem redo_from_call width read (a:Args F_WritingPage_redoWithCursor) :
  redoCall width read a=
  match read (fst a) with None=>None | Some r=>Some (expectedPage width r true) end.
Proof. unfold redoCall. now rewrite page_from_call. Qed.
Print Assumptions page_from_call.
Print Assumptions undo_from_call.
Print Assumptions redo_from_call.

(* A disk reload is paired by shared object identity. Two unrelated
   commands may spell exactly the same raw string. A mismatch in one
   pane drops that detached stack, not the other pane's command. *)
Definition sameKey (x y:option nat) : {x=y}+{x<>y}.
Proof. repeat decide equality. Defined.
Lemma external_exact x y :
  sameExternal x y=if sameKey x y then true else false.
Proof.
  destruct (sameKey x y) as [E|E].
  - subst. destruct y;[apply self_equal|reflexivity].
  - destruct x as [x|],y as [y|];try reflexivity;try contradiction.
    cbn [sameExternal]. destruct (Nat.eqb x y) eqn:H;[|reflexivity].
    apply eqb_true in H. now subst.
Qed.
Definition reloadSpec (forward:bool) target inverse (h:DiskStack) :=
  match (if forward then snd h else fst h) with
  | []=>(false,h)
  | k::rest=>if sameKey k target
             then (true,if forward then (inverse::fst h,rest) else (rest,inverse::snd h))
             else (false,h)
  end.
Theorem reload_transfer forward target inverse h :
  transferReload forward target inverse h=reloadSpec forward target inverse h.
Proof.
  unfold transferReload,reloadSpec,sides. cbn [fst snd].
  destruct (if forward then snd h else fst h) as [|key rest];[reflexivity|].
  cbn [nativeTransfer historyStep negb andb]. rewrite external_exact.
  now destruct (sameKey key target), forward.
Qed.
Definition stackTransfer (read:Lookup F_UndoHistory_Stack_transferReload 0 DiskStack)
    (keys:Lookup F_UndoHistory_Stack_transferReload 2 (option nat))
    (a:Args F_UndoHistory_Stack_transferReload) :=
  let '(self,(forward,(target,(inverse,_)))):=a in
  match read self,keys target,keys inverse with
  | Some h,Some k,Some v=>Some (transferReload forward k v h)
  | _,_,_=>None
  end.
Theorem reload_transfer_from_call read keys (a:Args F_UndoHistory_Stack_transferReload) :
  stackTransfer read keys a=
  let '(self,(forward,(target,(inverse,_)))):=a in
  match read self,keys target,keys inverse with
  | Some h,Some k,Some v=>Some (reloadSpec forward k v h)
  | _,_,_=>None
  end.
Proof.
  destruct a as [self [forward [target [inverse []]]]]. unfold stackTransfer.
  destruct (read self),(keys target),(keys inverse);try reflexivity. now rewrite reload_transfer.
Qed.

Definition movedDisk (forward:bool) key (h:DiskStack) : DiskStack :=
  match (if forward then snd h else fst h) with
  | []=>([],[])
  | x::rest=>if sameKey x (Some key)
             then if forward
                  then (Some 0::map oldDisk (fst h),map oldDisk rest)
                  else (map oldDisk rest,Some 0::map oldDisk (snd h))
             else ([],[])
  end.
Lemma old_identity key x :
  sameExternal (oldDisk x) (Some (S key))=if sameKey x (Some key) then true else false.
Proof. rewrite <-external_exact. now destruct x. Qed.
Lemma separate_panes forward key h :
  detached forward (Some (S key)) (Some 0) (previousDisks h)=movedDisk forward key h.
Proof.
  unfold detached,transferReload,previousDisks,movedDisk,sides.
  destruct h as [past future]. destruct forward;cbn [fst snd];[destruct future|destruct past];
    try reflexivity;cbn [map nativeTransfer historyStep andb negb];
    rewrite old_identity;now destruct (sameKey _ _).
Qed.

Definition diskArgument (images:nat->ReloadImage*bool) (key:option nat) :=
  match key with None=>None | Some n=>let '(item,file):=images n in Some (n,item,file) end.
Definition editorReload (read:Lookup F_Editor_replayReload 0 ReloadReads)
    (keys:Lookup F_Editor_replayReload 1 (option nat)) images (a:Args F_Editor_replayReload) :=
  let '(self,(arg,(forward,_))):=a in
  match read self,keys arg with
  | Some r,Some k=>replayCall r (diskArgument images k) forward
  | _,_=>None
  end.
Definition expectedReload r (images:nat->ReloadImage*bool) key forward :=
  if orb (loading r) (orb (readOnly r) (orb (inlineEdit r) (dirty r))) then Some NoReload else
  match key with
  | None=>None
  | Some n=>
    let '(item,file):=images n in
    let view:=match rawMode item,sourceAfterInstall r with
              | true,true | false,false=>Some (viewState item)
              | _,_=>None
              end in
    Some (InstallReload file item (currentImage r) view
           (movedDisk forward n (bodyDisks r)) (movedDisk forward n (sourceDisks r))
           (signalEdited r))
  end.
Theorem replay_from_call read keys images (a:Args F_Editor_replayReload) :
  editorReload read keys images a=
  let '(self,(arg,(forward,_))):=a in
  match read self,keys arg with
  | Some r,Some k=>expectedReload r images k forward
  | _,_=>None
  end.
Proof.
  destruct a as [self [arg [forward []]]]. unfold editorReload.
  destruct (read self) as [r|], (keys arg) as [k|];try reflexivity.
  unfold replayCall,reloadGuard,expectedReload.
  destruct (loading r), (readOnly r), (inlineEdit r), (dirty r);try reflexivity.
  destruct k as [n|];[|reflexivity]. unfold diskArgument.
  destruct (images n) as [item file]. rewrite !separate_panes.
  now destruct (rawMode item),(sourceAfterInstall r).
Qed.
Print Assumptions reload_transfer_from_call.
Print Assumptions replay_from_call.

(* The pre-transfer dispatcher also applies to heterogeneous stacks.
   Its output is the next call. An ordinary fragment is not a complete
   Version. In particular, selecting ResolvePriorInput only invokes the
   resolver and does not guarantee any Version was recovered. *)
Definition eligibility s r :=
  andb (rejoinedBound r)
    (andb (matches (view s) (currentView r))
      (andb (matches (epoch s) (inputEpoch r)) (projectionExpired s))).
Definition expectHead s r :=
  if restoredBound r then
    match serialized s with
    | Some (PublishedVersion v)=>PrepareVersion v
    | Some (FrozenSection None)=>RefusePreparation
    | Some (FrozenSection (Some id))=>
      if checkpointBound r then AskCheckpoint id (eligibility s r) else RefusePreparation
    | None=>if andb (basis s) (andb (resolveBound r) (negb (matches (epoch s) (inputEpoch r))))
            then ResolvePriorInput else PreparePlain
    end
  else PreparePlain.
Theorem prepare_exact s r : prepareHead s r=expectHead s r.
Proof.
  unfold prepareHead,expectHead,prepareEndpoint.
  destruct (serialized s) as [[v|[key|]]|], (restoredBound r);
    try reflexivity;cbn [askFrozen orb andb negb resolvePrior].
  all:try solve [destruct (basis s),(matches (epoch s) _),(resolveBound r);reflexivity].
  unfold canRejoin,eligibility. destruct (checkpointBound r);[|reflexivity].
  destruct (view s) as [id|].
  - destruct (rejoinedBound r);cbn [andb];[|reflexivity].
    now destruct (matches (Some id) _), (matches (epoch s) _).
  - now destruct (rejoinedBound r).
Qed.
Theorem prior_input_exact s r :
  prepareHead s r=ResolvePriorInput <->
  serialized s=None /\ restoredBound r=true /\ basis s=true /\
  matches (epoch s) (inputEpoch r)=false /\ resolveBound r=true.
Proof.
  rewrite prepare_exact. unfold expectHead.
  destruct (restoredBound r);[|intuition discriminate].
  destruct (serialized s) as [[v|[key|]]|];try solve [intuition discriminate].
  - destruct (checkpointBound r);intuition discriminate.
  - destruct (basis s),(resolveBound r),(matches _ _);intuition discriminate.
Qed.
Lemma bounded_test a b : Nat.ltb b a=negb (Nat.leb a b).
Proof.
  destruct (Nat.leb a b) eqn:H;[exact (less_false _ _ H)|].
  destruct (Nat.ltb b a) eqn:E;[reflexivity|]. apply less_true in E. congruence.
Qed.
Definition expectStart width r different (h:Stacks StateHead) (forward:bool) :=
  if orb (restoring r) (performingResize r) then Halt else
  match (if forward then snd h else fst h) with
  | []=>Halt
  | s::_=>match different with
    | None=>MissingHost
    | Some true=>Halt
    | Some false=>
      match externalKey s with
      | Some k=>if reloadBound r then ReplayExternal k forward else Halt
      | None=>
        let ready:=Prepare (expectHead s r) in
        match block s,replacing s with
        | Negative _,_=>ready
        | Offset i,Negative n=>if Nat.leb (i-n) (blocks r) then ready else Halt
        | Offset i,Offset n=>
          if Nat.leb (i+n) width then
            if Nat.leb (i+n) (blocks r) then ready else Halt
          else BlockOverflow
        end
      end
    end
  end.
Theorem start_exact width r different h forward :
  startStep width r different h forward=expectStart width r different h forward.
Proof.
  unfold startStep,stepGate,checkedGate,sides,expectStart. cbn [fst].
  destruct (orb (restoring r) (performingResize r));[reflexivity|].
  destruct (if forward then snd h else fst h) as [|s rest];[reflexivity|].
  destruct different as [[]|];try reflexivity.
  cbn [stackEmpty orb]. unfold startHead. rewrite prepare_exact.
  destruct (externalKey s);[reflexivity|]. destruct (block s) as [|i];[reflexivity|].
  destruct (replacing s);rewrite !bounded_test;now repeat destruct (Nat.leb _ _).
Qed.

Record EntryReads := entryReads {
  replay:ReplayReads; owner:Argument; headers:Stacks StateHead
}.
Definition preflight width (read:Lookup F_UndoHistory_step 0 EntryReads)
    (hosts:Lookup F_UndoHistory_step 1 Argument) (a:Args F_UndoHistory_step) :=
  let '(self,(edit,(forward,_))):=a in
  match read self with
  | None=>None
  | Some r=>
    let mismatch:=match hosts edit with
                  | None=>None | Some doc=>Some (negb (argumentEq (owner r) doc))
                  end in
    Some (startStep width (replay r) mismatch (headers r) forward)
  end.
Theorem preflight_from_call width read hosts (a:Args F_UndoHistory_step) :
  preflight width read hosts a=
  let '(self,(edit,(forward,_))):=a in
  match read self with
  | None=>None
  | Some r=>Some (expectStart width (replay r)
     (match hosts edit with None=>None | Some doc=>Some (negb (argumentEq (owner r) doc)) end)
     (headers r) forward)
  end.
Proof.
  destruct a as [self [edit [forward []]]]. unfold preflight.
  destruct (read self);[now rewrite start_exact|reflexivity].
Qed.
Print Assumptions preflight_from_call.
Print Assumptions prior_input_exact.

Lemma token_exact token id : matches token id=true <-> token=Some id.
Proof.
  destruct token as [i|];[|split;discriminate]. cbn [matches].
  split;[intro H;apply eqb_true in H;now subst|intro H;injection H as H;subst;apply self_equal].
Qed.
Theorem checkpoint_identity seal target :
  atCheckpoint seal target=true <-> exists id,
    target=Some id /\ seal=Some (FrozenSection (Some id)).
Proof.
  split.
  - destruct seal as [[v|key]|], target as [id|];try discriminate.
    intro H. apply token_exact in H. subst. now exists id.
  - intros [id [-> ->]]. cbn [atCheckpoint matches]. apply self_equal.
Qed.

(* Only the body/source pair still owning this very checkpoint can keep
   it unpublished. Checking the bytes of a different spelling would not
   establish the shared token or the original QString storage identity. *)
Definition peer r := if raw r then bodyCheckpoint r else sourceCheckpoint r.
Definition keepPair id eligible r :=
  eligible=true /\ isLoading r=false /\ bodyLoaded r=true /\ sourceLoaded r=true /\
  sourceChanged r=false /\ peer r=Some (FrozenSection (Some id)) /\
  ((projected r=true /\ pending r=Some id /\ hasSection r=true) \/
   (projected r=false /\ raw r=false /\ pending r=None /\
    originSize r=sourceSize r /\ originData r=sourceData r /\
    parked r=true /\ isAway r=true /\ parkedKey r=Some id /\
    sameBody r=true /\ sameRaw r=true /\ sourceLive r=true)).
Lemma alternative (a b c:bool) id flag :
  (if a then if b then KeepFrozen id else
    if c then KeepFrozen id else Materialize id flag else Materialize id flag)=KeepFrozen id <->
  a=true /\ (b=true \/ c=true).
Proof. destruct a,b,c;intuition discriminate. Qed.
Lemma negative_bit b : negb b=true <-> b=false.
Proof. destruct b;intuition discriminate. Qed.
Lemma no_pending (x:option nat) :
  (match x with Some _=>true | None=>false end)=false <-> x=None.
Proof. destruct x;intuition discriminate. Qed.
Lemma peer_test id seal :
  atCheckpoint seal (Some id)=true <-> seal=Some (FrozenSection (Some id)).
Proof.
  split.
  - intro H. apply checkpoint_identity in H. destruct H as [j [E S]]. now injection E as ->.
  - intro H. apply checkpoint_identity. now exists id.
Qed.
Ltac unpack_pair :=
  repeat match goal with
  | H: andb _ _=true |- _ => apply Damage.andb_iff in H;destruct H
  | H: negb _=true |- _ => apply negative_bit in H
  | H: matches _ _=true |- _ => apply token_exact in H
  | H: Nat.eqb _ _=true |- _ => apply eqb_true in H
  | H: atCheckpoint _ (Some _)=true |- _ => apply peer_test in H
  | H: (match pending _ with Some _=>true | None=>false end)=false |- _ => apply no_pending in H
  end.
Lemma ticket_eq_nat a b : a=b -> Nat.eqb a b=true.
Proof. intros ->. apply self_equal. Qed.
Ltac pack_pair :=
  repeat match goal with
  | |- andb _ _=true=>apply Damage.andb_iff;split
  | |- negb _=true=>apply negative_bit
  | |- matches _ _=true=>apply token_exact
  | |- Nat.eqb _ _=true=>apply ticket_eq_nat
  | |- atCheckpoint _ (Some _)=true=>apply peer_test
  | |- (match pending _ with Some _=>true | None=>false end)=false=>apply no_pending
  end.
Theorem keep_pair_exact id eligible r :
  resolveFrozen id eligible r=KeepFrozen id <-> keepPair id eligible r.
Proof.
  unfold resolveFrozen, keepPair, peer, returning, sameSnapshot.
  split.
  - intro H. apply alternative in H. destruct H as [H [J|J]];unpack_pair;tauto.
  - intro H. apply alternative. repeat match type of H with _ /\ _ => destruct H as [? H] end.
    split;[pack_pair;assumption|].
    destruct H as [H|H];[left|right];repeat match type of H with _ /\ _ => destruct H as [? H] end;pack_pair;auto.
Qed.
Print Assumptions keep_pair_exact.

(* Validate the specialisation used by bookStep against the independent
   heterogeneous preflight. New State{} and the inverse prepared for a
   version both start without a reload pointer or serialized companion. *)
Definition checkpointHeader (_:Bookmark) :=
  stateHead None (Negative 1) (Offset 0) None false None None true.
Definition versionHeaders (h:Stacks Bookmark) :=
  (map checkpointHeader (fst h),map checkpointHeader (snd h)).
Lemma checkpoint_gate width r different h forward :
  startStep width r different (versionHeaders h) forward=
  match stepGate (restoring r) (performingResize r) (fst (sides forward h)) different with
  | Stop=>Halt | HostRead=>MissingHost | Ready=>Prepare PreparePlain
  end.
Proof.
  rewrite start_exact. unfold expectStart,stepGate,checkedGate,sides,versionHeaders.
  destruct (orb (restoring r) (performingResize r));[reflexivity|].
  destruct forward; cbn [fst snd];[destruct (snd h)|destruct (fst h)];try reflexivity;
    destruct different as [[]|];try reflexivity;unfold expectHead;now destruct (restoredBound r).
Qed.
Theorem frozen_reply key eligible response :
  checkpointReply key eligible response=Rejoin key <->
  eligible=true /\ response=Some (FrozenSection (Some key)).
Proof.
  split.
  - destruct response as [[v|[id|]]|];try discriminate.
    cbn [checkpointReply]. destruct (andb _ _) eqn:H;[|discriminate].
    apply Damage.andb_iff in H. destruct H as [E D]. apply eqb_true in D. now subst.
  - intros [-> ->]. cbn [checkpointReply andb]. now rewrite self_equal.
Qed.
Print Assumptions checkpoint_gate.
Print Assumptions frozen_reply.

(* Link the actual editor receiver to the bound page receiver. The page
   reads are the observations at its own nested call, after any finish
   and settling of the projection. Keep other routes as explicit calls,
   with no fabricated page result. *)
Record Window := window {
  editorAt:Lookup F_Editor_stepHistory 0 EditorReads;
  pageOf:slot (signature F_Editor_stepHistory) 0 -> option (slot (signature F_WritingPage_stepWithCursor) 0);
  pageAt:Lookup F_WritingPage_stepWithCursor 0 PageReads
}.
Definition throughEditor width w (a:Args F_Editor_stepHistory) :=
  match editorStepCall (editorAt w) a with
  | None=>None
  | Some route=>
    let page:=match route with
              | Pane _ false forward=>
                match pageOf w (fst a) with
                | Some self=>pageCall width (pageAt w) (self,(forward,tt))
                | None=>None
                end
              | _=>None
              end in
    Some (route,page)
  end.
Theorem editor_checkpoint_frame broken cfg limit p small fixed extras last clipboard
    width w (a:Args F_Editor_stepHistory) :
  let '(self,(forward,_)):=a in let result:=throughEditor width w a in
  match editorAt w self with
  | None=>result=None
  | Some r=>
    let route:=expectedRoute r forward in
    match route with
    | Pane _ false k=>
      match pageOf w self with
      | None=>result=Some (route,None)
      | Some page=>
        match pageAt w page with
        | None=>result=Some (route,None)
        | Some view=>
          let next:=expectedPage width view k in
          result=Some (route,Some next) /\
          observationAt broken cfg limit p small fixed extras last clipboard width
            (atStep view) (pageDocument view) k (fst next)
        end
      end
    | _=>result=Some (route,None)
    end
  end.
Proof.
  destruct a as [self [forward []]]. unfold throughEditor.
  rewrite editor_from_call. cbn [fst]. destruct (editorAt w self) as [r|];[|reflexivity].
  destruct (expectedRoute r forward) as [|k|finish [] k];try reflexivity.
  destruct (pageOf w self) as [page|];[|reflexivity].
  rewrite page_from_call. destruct (pageAt w page) as [view|];[|reflexivity].
  split;[reflexivity|]. rewrite <-page_exact. unfold pageRun. cbn [fst]. apply checkpoint_frame.
Qed.
Print Assumptions editor_checkpoint_frame.
