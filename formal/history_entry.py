"""Extract the history dispatch, checkpoint and full-version replay paths.

Lists in the proof are newest first. The opposite end is removed for a
capacity limit. Reload, fragment replay and overlay edits are *calls*, not
failures of the full-version path. Keep them distinct at dispatch.
"""
if __package__:
    from .frames import methods, expect, init, early, returned, arrow
    from .grants import statements, literal
    from .native import checked, declaration
    from .viewport import expr, lower, strip, unique
else:
    from frames import methods, expect, init, early, returned, arrow
    from grants import statements, literal
    from native import checked, declaration
    from viewport import expr, lower, strip, unique


def dispatch(editor, page, reading):
    returned(unique(editor["isReadOnly"]), ("this.page.isReadOnly",))
    returned(unique(editor["inSource"]), ("==", ("this.pages.currentWidget",), "this.source"))
    formula = lower(expr(unique(unique(editor["editingFormula"])["inner"])),
                    {"this.formulaPanel": "panel", ("this.formulaPanel.isHidden",): "hidden"})
    guard, overlay, source, body = editor["stepHistory"]
    reject = lower(early(guard, False), {("this.isReadOnly",): "locked",
                                        ("this.editingFormula",): formula})
    checked(early(overlay, True) == ("this.readingEdit.stepHistory", "redo"), "overlay priority")
    checked(early(source, ("this.sourceHistory.step", "this.source", "redo")) == ("this.inSource",),
            "active source history")
    returned(body, ("this.page.stepWithCursor", "redo"))

    returned(unique(reading["active"]), ("!", ("this.targets.isEmpty",)))
    inactive, enabled, close, other = reading["stepHistory"]
    checked(early(inactive, False) == ("!", ("this.active",)), "reading activity")
    key, action = enabled["inner"]
    expect(key, ("if", "redoStep", ((("this.document",), "isRedoAvailable"),),
                 ((("this.document",), "isUndoAvailable"),)))
    direction, done = action["inner"]
    checked(list(map(expr, direction["inner"])) == ["redoStep", ("this.redo",), ("this.undo",)],
            "local reading replay")
    returned(done, True)
    expect(close, ("this.finish", True))
    returned(other, False)
    first, commit, detach, *_ = reading["finish"]
    checked(early(first, None) == ("!", ("this.active",)), "reading finish")
    expect(commit, ("this.commit",))
    expect(detach, ("this.targets.clear",))

    before, at, apply, after, restore, ok = page["stepWithCursor"]
    denied=lower(early(before,False),{("this.beforeUndoRedo.operator bool",):"before",
                 ("operator()", "this.beforeUndoRedo", "redo"):"aligned"})
    checked(list(map(expr,after["inner"]))==[("this.afterUndoRedo.operator bool",),
                       ("operator()","this.afterUndoRedo")],"after replay")
    expect(init(at, "at"), ("this.readingAnchor", ("this.history.readingBase", "redo")))
    checked(early(apply, False) == ("!", ("this.history.step", "this", "redo")), "body step")
    expect(restore, ("this.restoreReading", "at"))
    returned(ok, True)
    for name, redo in (("undoWithCursor", False), ("redoWithCursor", True)):
        expect(unique(page[name]), ("this.stepWithCursor", redo))

    return f"""
Inductive ReadingCall := NoReading | FinishReading | OverlayStep (redo:bool).
Definition readingCall (active undoAvailable redoAvailable redo:bool) :=
  if negb active then NoReading
  else if (if redo then redoAvailable else undoAvailable) then OverlayStep redo
  else FinishReading.
Inductive Route := Blocked | ReadingOnly (redo:bool) | Pane (finish raw redo:bool).
Definition editorCall (locked panel hidden active undoAvailable redoAvailable rawAfterReading redo:bool) :=
  if {reject} then Blocked else
  match readingCall active undoAvailable redoAvailable redo with
  | OverlayStep k=>ReadingOnly k
  | FinishReading=>Pane true rawAfterReading redo
  | NoReading=>Pane false rawAfterReading redo
  end.
Inductive PageEvent := BeforeUndoRedo | ReadAnchor (redo:bool)
  | CallStep (redo:bool) | AfterUndoRedo | RestoreAnchor.
Definition pageAttempt (before aligned after redo ok:bool) :=
  (if before then [BeforeUndoRedo] else []) ++
  (if {denied} then [] else
   ReadAnchor redo::CallStep redo::
    (if ok then (if after then [AfterUndoRedo] else []) ++ [RestoreAnchor] else [])).
(* Existing pageTrace theorems start at the completed preflight. *)
Definition pageTrace before after redo ok := pageAttempt before true after redo ok.
Definition pageUndo := false.
Definition pageRedo := true.
"""


def restore_program():
    edit = declaration("SourceEdit::Edit", complete=True)
    ctor = unique(n for n in edit["inner"] if n.get("kind") == "CXXConstructorDecl"
                  and n["type"]["qualType"] == "void (Document &)")
    fields = {n["name"]: expr(unique(n["inner"])) for n in edit["inner"]
              if n.get("kind") == "FieldDecl" and n["name"] in ("shift", "index", "valid", "staged", "rawLength")}
    checked(fields == {"shift": "0", "index": "0", "valid": True, "staged": False, "rawLength": ("-", "1")},
            "new transaction")
    initial = {n["anyInit"]["name"]: expr(unique(n["inner"])) for n in ctor["inner"] if "anyInit" in n}
    checked(all(initial[k] == "fieldDefault" for k in fields) and
            initial["grants"] == ("defaultValue", "QList<Grant>") and
            initial["applied"] == initial["rawRanges"] == ("defaultValue", "QList<TextDiff::Change>") and
            initial["builder"] == ("this.read",) and not ctor["inner"][-1].get("inner"), "fresh builder")
    returned(unique(statements(edit, "version")), ("rect", ("document.text",), ("document.rich",),
                                                 ("document.pieces",)))
    create, grant, result = statements(edit, "restore")
    expect(init(create, "edit"), "document")
    expect(grant, ("edit.grants.append", ("fields", "0", ((("document.text",), "size"),))))
    returned(result, ("&&", ("edit.stageProposal", ("version.text",), ("&", "version")),
                      ((("move", "edit"), "commit"), ("version.rich",))))
    # GrantProgram.proposeOne supplies stageProposal and RangeBuilder.
    literal(edit)
    _, _, storage, receipt, shift, done = statements(edit, "replace")
    condition, adopt, _ = storage["inner"]
    expect(condition, "version")
    expect(adopt, ("operator=", "this.spelling", "version.spelling"))
    expect(receipt, ("this.applied.append", ("fields", ("construct", "int", "pos"),
           ("construct", "int", "count"), ("construct", "int", ("+", "pos", "this.shift")),
           ("construct", "int", ("value.size",)))))
    expect(shift, ("+=", "this.shift", ("-", ("value.size",), "count")))
    returned(done, True)
    # SourceCallProgram.reconcileRequired imports the complete assembly
    # decision, including the whole-output exception for this receipt.
    return """
Record FileVersion := fileVersion { spellingOf:string; cacheOf:string; rootOf:nat }.
(* Width is the nonnegative limit of the C++ int receipt fields. None
   outside that domain means no translation, never a C++ rejection. *)
Definition fitsReceipt width old target :=
  andb (Nat.leb (size (spellingOf old)) width) (Nat.leb (size (spellingOf target)) width).
Definition versionCommit issued seen final old target :=
  let s:=units (spellingOf old) in
  let t:=units (spellingOf target) in
  match proposeOne s t 0 (length s) with
  | None=>None
  | Some out=>
    if andb (negb (reconcileRequired s out [(0,length t)])) (checkBoth issued seen final true true true)
    then Some (fileVersion (asString out) (cacheOf target) (rootOf target))
    else None
  end.
Definition restoreVersion width issued seen final old target :=
  if fitsReceipt width old target then Some (versionCommit issued seen final old target) else None.
"""


def binding(editor, name):
    for stmt in editor["Editor"]:
        node = strip(stmt)
        if node["kind"] != "CXXOperatorCallExpr" or len(node["inner"]) != 3:
            continue
        op, dest, value = node["inner"]
        if dest.get("name") == name.split(".")[-1] and expr(dest) == name:
            expect(op, "operator=")
            return strip(value)
    raise ValueError(name)


def swap(editor, step):
    hook = binding(editor, "this.page.history.swapVersion")
    flush, save, guard, result = hook["inner"][-1]["inner"]
    expect(flush, ("this.flushContent", "default"))
    expect(init(save, "old"), ("version", "this.committed"))
    checked(early(guard, ("defaultValue", "std::optional<UndoHistory::Version>")) ==
            ("!", ("this.replaceBody", "version", "anchor", "position")), "swap failure")
    returned(result, "old")
    write, clear, refresh, signal, success = editor["replaceBody"]
    checked(early(write, False) == ("!", ("restore", "this.committed", "version")), "body restore")
    expect(clear, ("=", "this.contentDirty", ("=", "this.sourceChanged", False)))
    expect(refresh, ("this.refreshBody", "anchor", "position"))
    checked(list(map(expr, signal["inner"])) == [("this.edited.operator bool",),
            ("operator()", "this.edited", ("this.serializedText", "this.markdown"), "this.html")],
            "notify after refresh")
    returned(success, True)
    _, take, _, render, resume, cursor, last, anchor, point, locate, _ = editor["refreshBody"]
    expect(init(take, "stack"), ("this.page.history.take", ("this.page.textCursor",), "default"))
    expect(render, ("this.render", "default"))
    expect(resume, ("this.page.history.resume", "this.page", ("move", "stack"), False))
    expect(init(cursor, "cursor"), ("this.page.document",))
    expect(init(last, "last"), ("-", ((("cursor.document",), "characterCount"),), "1"))
    expect(anchor, ("cursor.setPosition", ("qBound", "0", "anchor", "last"), "default"))
    expect(point, ("cursor.setPosition", ("qBound", "0", "position", "last"), "KeepAnchor"))
    expect(locate, ("locate", ("*", "this.page"), "cursor", "Preserve"))

    attempt, reject = step[16]["inner"]
    returned(reject, False)
    checked(strip(attempt).get("opcode") == "!", "reject failed transfer")
    call, source, dest, prepare = strip(unique(strip(attempt)["inner"]))["inner"]
    checked(list(map(expr, (call, source, dest))) == ["transfer", "from", "to"], "stack transfer")
    test, version = strip(prepare)["inner"][-1]["inner"][0]["inner"]
    expect(test, ("target.version.operator bool",))
    block, a, p, store, ok = version["inner"]
    expect(block, ("=", "inverse.block", ("-", "1")))
    expect(a, ("=", "inverse.anchor", ("cursor.anchor",)))
    expect(p, ("=", "inverse.position", ("cursor.position",)))
    expect(store, ("operator=", "inverse.version", ("operator()", "this.swapVersion",
                   ("operator*", "target.version"), "target.anchor", "target.position")))
    returned(ok, ("inverse.version.has_value",))
    check, success = step[17]["inner"]
    expect(check, ("state.version.operator bool",))
    limits, done = success["inner"]
    expect(limits, ("this.setLimits", "this.undoLimit", "this.redoLimit"))
    returned(done, True)
    return """
Record Bookmark := bookmark { saved:FileVersion; markAnchor:Argument; markPoint:Argument }.
Definition boundedPosition last x :=
  match x with Negative _=>0 | Offset n=>Nat.min n last end.
Definition refreshed last m :=
  (boundedPosition last (markAnchor m),boundedPosition last (markPoint m)).
Definition swapVersion issued seen final active target :=
  match versionCommit issued seen final (saved active) (saved target) with
  | None=>None
  | Some installed=>Some (bookmark installed (markAnchor target) (markPoint target),
                          bookmark (saved active) (markAnchor active) (markPoint active))
  end.
"""


def stacks(history, stack):
    returned(unique(history["canUndo"]), ("!", ("this.past.isEmpty",)))
    returned(unique(history["canRedo"]), ("!", ("this.future.isEmpty",)))
    returned(unique(stack["empty"]), ("&&", ("this.past.isEmpty",), ("this.future.isEmpty",)))
    forward = ("if", "redo", "this.future", "this.past")
    backward = ("if", "redo", "this.past", "this.future")
    pick, endpoint = history["readingBase"]
    expect(init(pick, "stack"), forward)
    returned(endpoint, ("if", ("stack.isEmpty",), ("-", "1"), (("stack.constLast",), "readingBase")))
    step = history["step"]
    expect(init(step[1], "from"), forward)
    expect(init(step[2], "to"), backward)
    guard = early(step[3], False)
    checked(guard[0]=="||" and guard[2]==("!=", (("from.constLast",),"requiredStop"),"this.activeStop"),
            "wrong projection must not consume history")
    guard=guard[1]
    checked(guard[:1] == ("||",) and guard[2] == ("operator!=", "this.doc", ("edit.document",)),
            "only dereference the host after local guards")
    local = lower(guard[1], {"this.restoring": "busy", "this.resizing": "resize",
                            ("from.isEmpty",): "(stackEmpty src)"})
    target = (("from.constLast",), "reload")
    checked(early(step[4], ("&&", ("this.replayReload.operator bool",),
            ("operator()", "this.replayReload", target, "redo"))) == ((target, "operator bool"),),
            "external snapshots take precedence")
    block = (("from.last",), "block")
    checked(early(step[5], False) == ("&&", (">=", block, "0"), (">", ("+", block,
            (("from.last",), "replaceCount")), (arrow("this.doc", "blockCount"),))),
            "whole document has block -1")
    checked(list(map(expr, init(step[6], "guard")["inner"])) == ["this.restoring", True], "busy scope")
    expect(init(step[8], "state"), ("from.constLast",))
    expect(init(step[15], "cursor"), ("edit.textCursor",))
    for name, field, limit in (("undo", "past", "undoLimit"), ("redo", "future", "redoLimit")):
        index = int(name == "redo")
        expect(history["setLimits"][index], ("=", "this." + limit, ("qMax", "0", name)))
        loop = history["setLimits"][index + 2]
        checked(loop["kind"] == "WhileStmt" and list(map(expr, loop["inner"])) == [
                (">", ("this." + field + ".size",), "this." + limit), ("this." + field + ".removeFirst",)],
                "discard oldest " + field)
    expect(history["setLimits"][-1], ("this.notify",))
    clear, conditional, mark, notify = history["checkpoint"]
    expect(clear, ("this.future.clear",))
    admit, actions = conditional["inner"]
    expect(admit, (">", "this.undoLimit", "0"))
    decl, block, anchor, point, retain, push, shrink = actions["inner"]
    checked(init(decl, "state")["kind"] == "InitListExpr", "fresh checkpoint")
    expect(block, ("=", "state.block", ("-", "1")))
    expect(anchor, ("=", "state.anchor", ("cursor.anchor",)))
    expect(point, ("=", "state.position", ("cursor.position",)))
    expect(retain, ("operator=", "state.version", ("move", "version")))
    expect(push, ("this.past.append", ("move", "state")))
    checked(list(map(expr, shrink["inner"])) == [(">", ("this.past.size",), "this.undoLimit"),
            ("this.past.removeFirst",)], "discard old checkpoint")
    expect(mark, ("=", "this.newCommand", True))
    expect(notify, ("this.notify",))
    conditional, detach = history["take"]
    expect(conditional["inner"][0], "checkpoint")
    empty = ("defaultValue", "QList<UndoHistory::State>")
    returned(detach, ("fields", ("exchange", "this.past", empty), ("exchange", "this.future", empty),
                     ("cursor.anchor",), ("cursor.position",)))
    _, past, future, command, cap, select = history["resume"]
    expect(past, ("operator=", "this.past", ("move", "stack.past")))
    expect(future, ("operator=", "this.future", ("move", "stack.future")))
    expect(command, ("=", "this.newCommand", True))
    expect(cap, ("this.setLimits", "this.undoLimit", "this.redoLimit"))
    expect(select["inner"][0], ("&&", "selection", ("||", ("this.canUndo",), ("this.canRedo",))))
    return f"""
Definition Stacks (A:Type) := (list A * list A)%type.
Definition stackEmpty {{A}} (xs:list A) := match xs with []=>true | _=>false end.
Definition bothEmpty {{A}} (h:Stacks A) := andb (stackEmpty (fst h)) (stackEmpty (snd h)).
Definition canUndo {{A}} (h:Stacks A) := negb (stackEmpty (fst h)).
Definition canRedo {{A}} (h:Stacks A) := negb (stackEmpty (snd h)).
Definition sides {{A}} (redo:bool) (h:Stacks A) :=
  (if redo then snd h else fst h, if redo then fst h else snd h).
Definition readingBase (redo:bool) (h:Stacks Argument) :=
  match fst (sides redo h) with []=>Negative 1 | x::_=>x end.
Definition nonnegative x := match x with Negative _=>0 | Offset n=>n end.
Fixpoint removeOldest {{A}} (xs:list A) :=
  match xs with []=>[] | [x]=>[] | x::rest=>x::removeOldest rest end.
Fixpoint reduceStack {{A}} fuel cap (xs:list A) :=
  match fuel with
  | 0=>xs
  | S k=>if Nat.ltb cap (length xs) then reduceStack k cap (removeOldest xs) else xs
  end.
Definition setLimits {{A}} undo redo (h:Stacks A) :=
  (reduceStack (length (fst h)) undo (fst h),reduceStack (length (snd h)) redo (snd h)).
Definition checkpoint cap (h:Stacks Bookmark) v a p : Stacks Bookmark :=
  let past:=fst h in
  (if Nat.ltb 0 cap then
    let next:=bookmark v a p::past in
    if Nat.ltb cap (length next) then removeOldest next else next
   else past, []).
Inductive StepGate := Stop | HostRead | Ready.
Definition checkedGate {{A}} (busy resize:bool) (src:list A) (different:option bool) (aligned:bool) :=
  if {local} then Stop else
  match different with None=>HostRead | Some true=>Stop | Some false=>if aligned then Ready else Stop end.
(* Whole-version checkpoints have no temporary row on either side. *)
Definition stepGate {{A}} busy resize (src:list A) different := checkedGate busy resize src different true.
(* The State created by checkpoint and its inverse both have block=-1,
   no external reload and no serialized, deferred or fragment fields. *)
Inductive StepEffect := Refused | UnknownHost | WiderReceipt | Applied (now:Bookmark).
Definition bookStep width issued seen final busy resize different undo redo
                    (active:Bookmark) (h:Stacks Bookmark) forward :=
  let from:=fst (sides forward h) in let to:=snd (sides forward h) in
  match stepGate busy resize from different with
  | Stop=>(Refused,h)
  | HostRead=>(UnknownHost,h)
  | Ready=>
    match from with
    | []=>(Refused,h)
    | target::_=>
      if fitsReceipt width (saved active) (saved target) then
        match nativeTransfer false from to (swapVersion issued seen final active) with
        | None=>(Refused,h)
        | Some (live,rest,inverse)=>(Applied live,setLimits undo redo (sides forward (rest,inverse)))
        end
      else (WiderReceipt,h)
    end
  end.
"""


def replay(step):
    main, sealed, pending = step[14]["inner"]
    expect(main, ("&&", ("state.serialized.operator bool",), ("this.restored.operator bool",)))
    current, saved, _, frozen = unique(sealed["inner"])["inner"]
    expect(init(current, "saved"), ("get_if", ("&", ("operator*", "state.serialized"))))
    expect(saved, "saved")
    prior, gate, eligible, decision, available, resolve = frozen["inner"]
    expect(init(prior, "target"), ("get", ("operator*", "state.serialized")))
    reject = lower(early(gate, False), {("target.operator bool",): "live",
                                       ("this.resolveCheckpoint.operator bool",): "hasResolver"})
    valid = lower(expr(init(eligible, "eligible")), {
        ("this.rejoined.operator bool",): "paired", ("state.view.operator bool",): "hasView",
        ("operator==", "state.view", (arrow("this.doc", "documentLayout"),)): "sameView",
        ("operator==", ("state.input.epoch.lock",), "this.inputEpoch"): "sameEpoch",
        ("state.projection.expired",): "expired"})
    expect(init(decision, "decision"), ("operator()", "this.resolveCheckpoint", "target", "eligible"))
    checked(early(available, False) == ("!", ("decision.operator bool",)), "checkpoint resolution")
    use, result, publish, other = resolve["inner"]
    expect(init(use, "published"), ("get_if", ("&", ("operator*", "decision"))))
    expect(result, "published")
    expect(publish, ("operator=", "version", ("*", "published")))
    accept, set_rejoin, discard = other["inner"]
    matched = lower(expr(accept), {"eligible": "eligible",
                    ("operator==", ("get", ("operator*", "decision")), "target"): "(Nat.eqb reply key)"})
    expect(set_rejoin, ("=", "rejoin", True))
    returned(discard, False)
    checked(pending["kind"] == "IfStmt", "ReplayProgram.resolvePrior handles deferred input")
    return f"""
Inductive Sealed := PublishedVersion (v:FileVersion) | FrozenSection (identity:option nat).
Inductive Preparation := RefusePreparation | PreparePlain | ResolvePriorInput
  | PrepareVersion (v:FileVersion) | AskCheckpoint (key:nat) (eligible:bool) | Rejoin (key:nat).
Definition canRejoin (paired hasView sameView sameEpoch expired:bool) := {valid}.
Definition askFrozen (id:option nat) (hasResolver eligible:bool) :=
  let live:=match id with None=>false | _=>true end in
  if {reject} then RefusePreparation else
  match id with Some key=>AskCheckpoint key eligible | None=>RefusePreparation end.
Definition prepareEndpoint (seal:option Sealed) (restore bound sameEpoch resolver checkpoint eligible:bool) :=
  let hasSaved:=match seal with Some _=>true | None=>false end in
  if andb hasSaved restore then
    match seal with
    | Some (PublishedVersion v)=>PrepareVersion v
    | Some (FrozenSection id)=>askFrozen id checkpoint eligible
    | None=>RefusePreparation
    end
  else if resolvePrior hasSaved restore bound (negb sameEpoch) resolver then ResolvePriorInput
       else PreparePlain.
Definition checkpointReply key (eligible:bool) (answer:option Sealed) :=
  match answer with
  | Some (PublishedVersion v)=>PrepareVersion v
  | Some (FrozenSection (Some reply))=>if {matched} then Rejoin key else RefusePreparation
  | _=>RefusePreparation
  end.

(* Arbitrary top State, prior to any version, table or fragment
   preparation. A reload callback takes priority over the block read. *)
Record StateHead := stateHead {{
  externalKey:option nat; block:Argument; replacing:Argument;
  serialized:option Sealed; basis:bool; view:option nat;
  epoch:option nat; projectionExpired:bool
}}.
Record ReplayReads := replayReads {{
  restoring:bool; performingResize:bool; blocks:nat;
  reloadBound:bool; restoredBound:bool; resolveBound:bool;
  checkpointBound:bool; rejoinedBound:bool; currentView:nat; inputEpoch:nat
}}.
Definition matches (token:option nat) key :=
  match token with None=>false | Some n=>Nat.eqb n key end.
Definition prepareHead s r :=
  let sameEpoch:=matches (epoch s) (inputEpoch r) in
  let eligible:=canRejoin (rejoinedBound r)
        (match view s with None=>false | Some _=>true end)
        (matches (view s) (currentView r)) sameEpoch (projectionExpired s) in
  prepareEndpoint (serialized s) (restoredBound r) (basis s)
    sameEpoch (resolveBound r) (checkpointBound r) eligible.
Inductive StartStep := Halt | MissingHost | BlockOverflow
  | ReplayExternal (key:nat) (forward:bool) | Prepare (action:Preparation).
Definition startHead width r forward s :=
  match externalKey s with
  | Some key=>if reloadBound r then ReplayExternal key forward else Halt
  | None=>
    let ready:=Prepare (prepareHead s r) in
    match block s with
    | Negative _=>ready
    | Offset first=>
      match replacing s with
      | Negative k=>if Nat.ltb (blocks r) (first-k) then Halt else ready
      | Offset n=>if Nat.ltb width (first+n) then BlockOverflow
                  else if Nat.ltb (blocks r) (first+n) then Halt else ready
      end
    end
  end.
Definition startStep width r different (h:Stacks StateHead) forward :=
  let src:=fst (sides forward h) in
  match stepGate (restoring r) (performingResize r) src different with
  | Stop=>Halt
  | HostRead=>MissingHost
  | Ready=>match src with []=>Halt | s::_=>startHead width r forward s end
  end.

"""


def reload_program(editor, stack):
    reset, entry, block, previous, push = stack["checkpointReload"]
    expect(reset, ("this.future.clear",))
    checked(init(entry, "entry")["kind"] == "InitListExpr", "reload entry")
    expect(block, ("=", "entry.block", ("-", "1")))
    expect(previous, ("operator=", "entry.reload", "previous"))
    expect(push, ("this.past.append", ("move", "entry")))
    result = unique(stack["transferReload"])
    checked(result["kind"] == "ReturnStmt", "reload result")
    call, source, dest, prepare = strip(unique(result["inner"]))["inner"]
    expect(call, "transfer")
    expect(source, ("if", "redo", "this.future", "this.past"))
    expect(dest, ("if", "redo", "this.past", "this.future"))
    gate, rank, inverse, done = strip(prepare)["inner"][-1]["inner"]
    checked(early(gate, False) == ("operator!=", "entry.reload", "target"), "reload identity")
    expect(rank, ("=", "out.block", ("-", "1")))
    expect(inverse, ("operator=", "out.reload", "inverse"))
    returned(done, True)

    peers = binding(editor, "this.page.history.replayReload")
    op, raw, callback = peers["inner"]
    expect(op, "operator=")
    expect(raw, "this.sourceHistory.replayReload")
    returned(unique(strip(callback)["inner"][-1]["inner"]), ("this.replayReload", "target", "redo"))
    guard, point, body, source, move_body, move_source, drop_body, drop_source, install, view, resume, notify, ok = \
        editor["replayReload"]
    deny = lower(early(guard, False), {"this.loading": "loading", ("this.isReadOnly",): "locked",
                 ("this.editingInlineContent",): "inlineEdit", "this.contentDirty": "dirty"})
    expect(init(point, "inverse"), ("this.reloadPoint", arrow("target", "file")))
    returned(unique(editor["reloadPoint"]), ("make_shared", ("construct", "UndoHistory::Reload",
             ("fields", ("version", "this.committed"), ("this.serializedText", "this.markdown"),
              ("this.lineEndingName",), ("this.viewPosition",), "file"))))
    for name, who, take, movement, drop, attach in (
            ("body", "this.page", body, move_body, drop_body, editor["resumeReload"][0]),
            ("raw", "this.source", source, move_source, drop_source, editor["resumeReload"][1])):
        host = "this.page.history" if name == "body" else "this.sourceHistory"
        expect(init(take, name), (host + ".take", (who + ".textCursor",), "default"))
        expect(init(movement, name + "Moved"), (name + ".transferReload", "redo", "target", "inverse"))
        empty = ("defaultValue", "QList<State>")
        checked(list(map(expr, drop["inner"])) == [("!", name + "Moved"),
                ("operator=", name, ("fields", empty, empty, "fieldDefault", "fieldDefault"))],
                "detach mismatched " + name)
        expect(attach, (host + ".resume", who, ("move", name), False))
    raw_text = ((arrow("target", "raw"), "get"),)
    rich = ((arrow("target", "version"), "rich"),)
    expect(install, ("this.installReload", raw_text, rich, arrow("target", "ending"),
           arrow("target", "file"), ("&", arrow("target", "version"))))
    visible, restore = view["inner"]
    expect(visible, ("==", (arrow("target", "view"), "raw"), ("this.inSource",)))
    expect(restore, ("this.restoreView", arrow("target", "view"), "default"))
    expect(resume, ("this.resumeReload", ("move", "body"), ("move", "raw")))
    checked(list(map(expr, notify["inner"])) == [("this.edited.operator bool",),
            ("operator()", "this.edited", raw_text, rich)], "reload notification")
    returned(ok, True)
    return f"""
(* Project stack entries to the identity of State.reload. None is a
   null shared_ptr, including ordinary non-reload entries. *)
Definition DiskStack := Stacks (option nat).
Definition checkpointReload (h:DiskStack) (previous:option nat) : DiskStack := (previous::fst h,[]).
Definition sameExternal (a b:option nat) :=
  match a,b with None,None=>true | Some x,Some y=>Nat.eqb x y | _,_=>false end.
Definition transferReload forward (target inverse:option nat) (h:DiskStack) :=
  let '(src,dst):=sides forward h in
  match nativeTransfer false src dst
        (fun x=>if sameExternal x target then Some (tt,inverse) else None) with
  | None=>(false,h)
  | Some (_,rest,next)=>(true,sides forward (rest,next))
  end.
Definition reloadGuard (loading locked inlineEdit dirty:bool) := {deny}.
Definition detached forward target inverse h : DiskStack :=
  let '(ok,stack):=transferReload forward target inverse h in if ok then stack else ([],[]).
(* Use a fresh name zero for the one new shared_ptr. Old allocation
   names are shifted together, including equal snapshots in both panes. *)
Definition oldDisk x := match x with None=>None | Some k=>Some (S k) end.
Definition previousDisks (h:DiskStack) : DiskStack :=
  (map oldDisk (fst h),map oldDisk (snd h)).
Record ReloadImage := reloadImage {{
  imageVersion:FileVersion; wire:string; ending:string; rawMode:bool; viewState:Text
}}.
Record ReloadReads := reloadReads {{
  loading:bool; readOnly:bool; inlineEdit:bool; dirty:bool;
  currentImage:ReloadImage; bodyDisks:DiskStack; sourceDisks:DiskStack;
  sourceAfterInstall:bool; signalEdited:bool
}}.
Inductive ReloadCall :=
| NoReload
| InstallReload (file:bool) (target inverse:ReloadImage)
    (view:option Text) (body raw:DiskStack) (notify:bool).
Definition replayCall (r:ReloadReads) (arg:option (nat*ReloadImage*bool)) forward :=
  if reloadGuard (loading r) (readOnly r) (inlineEdit r) (dirty r) then Some NoReload else
  match arg with
  | None=>None
  | Some (n,target,file)=>
    let move h:=detached forward (Some (S n)) (Some 0) (previousDisks h) in
    let same:=if rawMode target then sourceAfterInstall r else negb (sourceAfterInstall r) in
    let view:=if same then Some (viewState target) else None in
    Some (InstallReload file target (currentImage r) view
          (move (bodyDisks r)) (move (sourceDisks r)) (signalEdited r))
  end.

"""


def extract_history_entry():
    editor = methods("editor/editor.h", "Editor", {
        "Editor": 0, "isReadOnly": 0, "inSource": 0, "editingFormula": 0, "stepHistory": 1,
        "replaceBody": 3, "refreshBody": 2, "reloadPoint": 1, "replayReload": 2, "resumeReload": 2})
    page = methods("editor/writingpage.h", "WritingPage",
                   {"stepWithCursor": 1, "undoWithCursor": 0, "redoWithCursor": 0})
    reading = methods("editor/readingedit.h", "ReadingEdit", {"stepHistory": 1, "active": 0, "finish": 1})
    history = methods("editor/undohistory.h", "UndoHistory", {
        "step": 2, "readingBase": 1, "canUndo": 0, "canRedo": 0, "checkpoint": 2,
        "setLimits": 2, "take": 2, "resume": 3, "atCheckpoint": 1})
    stack = methods("editor/undohistory.h", "UndoHistory::Stack",
                    {"checkpointReload": 1, "transferReload": 3, "empty": 0})
    draft = methods("editor/draftlines.h", "Logical::DraftLines", {"returningTo": 3})
    return ("From Corelib Require Import Lists.ListDef.\n"
            "Require Import EditRender StringEditor Transfer ReplayProgram Lifetime GrantProgram SourceCallProgram.\n"
            "Set Implicit Arguments.\n" + dispatch(editor, page, reading) + restore_program()
            + swap(editor, history["step"]) + stacks(history, stack) + replay(history["step"])
            + resolver(editor, history, draft) + reload_program(editor, stack))


def resolver(editor, history, draft):
    read, test = history["atCheckpoint"]
    lookup = init(read, "value", "const std::shared_ptr<const Logical::FrozenDraft> *")
    present, variant, empty = lookup["inner"]
    expect(present, ("this.serialized.operator bool",))
    expect(variant, ("get_if", ("&", ("operator*", "this.serialized"))))
    checked(lookup["kind"] == "ConditionalOperator" and strip(empty)["kind"] == "CXXNullPtrLiteralExpr",
            "empty serialized value")
    returned(test, ("&&", ("&&", "value", ("target.operator bool",)), ("operator==", ("*", "value"), "target")))
    change = unique(draft["returningTo"])
    checked(change["kind"] == "ReturnStmt", "draft return")
    endpoint = arrow("this.endpoint", "checkpoint")
    away = lower(expr(unique(change["inner"])), {
        ("this.endpoint.operator bool",): "present", arrow("this.endpoint", "away"): "away",
        ("value.operator bool",): "live",
        ("operator==", ((endpoint, "lock"),), "value"): "sameKey",
        ("operator==", "this.body.doc", "rich"): "bodyMatch",
        ("operator==", "this.source.doc", "raw"): "rawMatch",
        ("this.source.current",): "sourceCurrent"})
    assign, raw, callback = binding(editor, "this.page.history.resolveCheckpoint")["inner"]
    expect(assign, "operator=")
    expect(raw, "this.sourceHistory.resolveCheckpoint")
    pair, load = strip(callback)["inner"][-1]["inner"]
    guard, alternatives = pair["inner"]
    member = (("if", ("this.inSource",), "this.page.history", "this.sourceHistory"), "atCheckpoint")
    test = lower(expr(guard), {"eligible": "eligible", "this.loading": "(isLoading r)",
        "this.bodyLoaded": "(bodyLoaded r)", "this.sourceLoaded": "(sourceLoaded r)",
        "this.sourceChanged": "(sourceChanged r)", (member, "target"): "(atCheckpoint peer (Some key))"})
    paired, local = alternatives["inner"]
    already = lower(early(paired, "target"), {"this.projectedDraft": "(projected r)",
        ("operator==", "this.pendingSection", "target"): "(matches (pending r) key)",
        ("this.sectionSpelling.operator bool",): "(hasSection r)"})
    origins = (arrow("target", "origins"), "text")
    back = lower(early(local, "target"), {"this.projectedDraft": "(projected r)",
        ("this.inSource",): "(raw r)", ("this.pendingSection.operator bool",): "hasPending",
        ("sameSnapshot", origins, "this.markdown"): "same",
        ("this.draft.returningTo", "target", ("this.page.document",), ("this.source.document",)): "returns"})
    returned(load, ("materialize", ("if", ("&&", ("target.operator bool",),
            ((arrow("target", "cold"), "operator bool"),)), (arrow("target", "restore"),), "target")))
    return f"""
Definition atCheckpoint (seal:option Sealed) target :=
  match seal,target with
  | Some (FrozenSection key), Some n=>matches key n
  | _,_=>false
  end.
Definition returning (present away live sameKey bodyMatch rawMatch sourceCurrent:bool) := {away}.
Record PairReads := pairReads {{
  isLoading:bool; bodyLoaded:bool; sourceLoaded:bool; sourceChanged:bool; raw:bool;
  bodyCheckpoint:option Sealed; sourceCheckpoint:option Sealed;
  projected:bool; pending:option nat; hasSection:bool;
  originSize:nat; sourceSize:nat; originData:nat; sourceData:nat;
  parked:bool; isAway:bool; parkedKey:option nat; sameBody:bool; sameRaw:bool; sourceLive:bool;
  cold:bool
}}.
Inductive ResolveCall := KeepFrozen (id:nat) | Materialize (id:nat) (restoreCold:bool).
Definition resolveFrozen key (eligible:bool) r :=
  let peer:=if raw r then bodyCheckpoint r else sourceCheckpoint r in
  let hasPending:=match pending r with Some _=>true | None=>false end in
  let same:=sameSnapshot (originSize r) (sourceSize r) (originData r) (sourceData r) in
  let returns:=returning (parked r) (isAway r) true (matches (parkedKey r) key)
                         (sameBody r) (sameRaw r) (sourceLive r) in
  let load:=Materialize key (cold r) in
  if {test} then if {already} then KeepFrozen key else
                   if {back} then KeepFrozen key else load
  else load.
"""
