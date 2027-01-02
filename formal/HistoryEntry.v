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

Definition unchanged t a b := andb (sameTicket t a) (sameTicket t b).

Lemma whole_receipt old out :
  reconcileRequired old out [(0,length out)]=false.
Proof. unfold reconcileRequired,coversOutput. now rewrite !self_equal. Qed.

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

(* The implementation discards one oldest entry per iteration. Its
   independent contract keeps the most recent cap entries. *)

Definition recent {A} undo redo (h:Stacks A) :=
  (firstn undo (fst h),firstn redo (snd h)).

Definition setLimitsCall (find:Lookup F_UndoHistory_setLimits 0 (Stacks Bookmark))
                         (a:Args F_UndoHistory_setLimits) :=
  let '(self,(undo,(redo,_))):=a in
  match find self with
  | None=>None
  | Some h=>Some (setLimits (nonnegative undo) (nonnegative redo) h)
  end.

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

Definition expectedBooks width ctx host forward :=
  let b:=history ctx in let bound:=budget b in
  expectedStep width (clock ctx) (busy ctx) (resizing ctx) (differentHost ctx host)
    (backlog bound) (ahead bound) (current ctx)
    (recent (backlog bound) (ahead bound) (commands b)) forward.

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

(* The incremental side consumes the actual installed checkpoint and
   transferred stacks. The independent reference reads the pre-state. *)
Definition replayMachine broken cfg m installedVersion :=
  let atoms:=relex broken (physical (inputUnits installedVersion)) (lexicon m) in
  machine installedVersion atoms
    (update paintRow keyEq cfg (liveKeys cfg atoms) (installed m)).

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

Definition observationAt broken cfg limit p small fixed extras last clipboard width ctx host forward :=
  let b:=history ctx in let caps:=budget b in
  stepObservation broken cfg limit p small fixed extras last clipboard
    width (differentHost ctx host) (backlog caps) (ahead caps)
    (current ctx) (installedBooks b) forward.

(* A checkpoint survives a round trip even when the two versions
   have identical source text but different caches or tree roots. *)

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

Definition readingStepCall (read:Lookup F_ReadingEdit_stepHistory 0 Overlay)
                           (a:Args F_ReadingEdit_stepHistory) :=
  let '(self,(forward,_)):=a in
  match read self with None=>None | Some o=>Some (localHistory o forward) end.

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

Definition undoCall width (read:Lookup F_WritingPage_undoWithCursor 0 PageReads)
                    (a:Args F_WritingPage_undoWithCursor) :=
  pageCall width read (fst a,(pageUndo,tt)).
Definition redoCall width (read:Lookup F_WritingPage_redoWithCursor 0 PageReads)
                    (a:Args F_WritingPage_redoWithCursor) :=
  pageCall width read (fst a,(pageRedo,tt)).

(* A disk reload is paired by shared object identity. Two unrelated
   commands may spell exactly the same raw string. A mismatch in one
   pane drops that detached stack, not the other pane's command. *)
Definition sameKey (x y:option nat) : {x=y}+{x<>y}.
Proof. repeat decide equality. Defined.

Definition reloadSpec (forward:bool) target inverse (h:DiskStack) :=
  match (if forward then snd h else fst h) with
  | []=>(false,h)
  | k::rest=>if sameKey k target
             then (true,if forward then (inverse::fst h,rest) else (rest,inverse::snd h))
             else (false,h)
  end.

Definition stackTransfer (read:Lookup F_UndoHistory_Stack_transferReload 0 DiskStack)
    (keys:Lookup F_UndoHistory_Stack_transferReload 2 (option nat))
    (a:Args F_UndoHistory_Stack_transferReload) :=
  let '(self,(forward,(target,(inverse,_)))):=a in
  match read self,keys target,keys inverse with
  | Some h,Some k,Some v=>Some (transferReload forward k v h)
  | _,_,_=>None
  end.

Definition movedDisk (forward:bool) key (h:DiskStack) : DiskStack :=
  match (if forward then snd h else fst h) with
  | []=>([],[])
  | x::rest=>if sameKey x (Some key)
             then if forward
                  then (Some 0::map oldDisk (fst h),map oldDisk rest)
                  else (map oldDisk rest,Some 0::map oldDisk (snd h))
             else ([],[])
  end.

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

(* Validate the specialisation used by bookStep against the independent
   heterogeneous preflight. New State{} and the inverse prepared for a
   version both start without a reload pointer or serialized companion. *)
Definition checkpointHeader (_:Bookmark) :=
  stateHead None (Negative 1) (Offset 0) None false None None true.
Definition versionHeaders (h:Stacks Bookmark) :=
  (map checkpointHeader (fst h),map checkpointHeader (snd h)).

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
