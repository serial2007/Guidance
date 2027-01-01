"""Lower the candidate and replay decisions in the body writer.

Producers (diff, token map, cell escaping, project, range builder) may
supply arbitrary proposals. This layer never presupposes they round trip.
Only the final candidate passed to rendersAsEdited may authorize staging.
"""
if __package__:
    from .frames import methods, init, checked, returned, expect, early, expr, strip
    from .viewport import lower
else:
    from frames import methods, init, checked, returned, expect, early, expr, strip
    from viewport import lower


def result(node, value, flag):
    checked(node["kind"] == "ReturnStmt", "projection return")
    pair = strip(node["inner"][0])
    checked(pair["kind"] in ("CXXConstructExpr", "InitListExpr") and
            tuple(map(expr, pair["inner"])) == (value, flag), "projection value and exact flag")


def baseline(body):
    direct, changed, merge, accept, stop, builder, loop, commit, last, fallback = body
    test, ret = direct["inner"]
    predicate = lower(expr(test), {
        ("output.isEmpty",): "(equal output [])",
        ("operator==", "source", "this.exported"): "(equal source previous)",
        ("this.visible.runs.isEmpty",): "noRuns",
        ("text.isEmpty",): "(equal text [])",
        ("operator==", "this.visible.text", "text"): "(equal visible text)"})
    result(ret, "output", ("verify", "output"))
    differs, splices = changed["inner"]
    expect(differs, ("operator!=", "this.visible.text", "text"))
    delta, mapping, left, take_left, right, take_right = splices["inner"]
    expect(init(delta, "delta"), ("this.edits", "text"))
    expect(init(mapping, "map"), ("mapSource", "source"))
    for var, item, branch in [("left", left, take_left), ("right", right, take_right)]:
        expect(init(item, var), ("this.splice", "source", "text", "map", "delta", var == "right"))
        available = var if var == "left" else ("&&", var, ("!=", var, "left"))
        guard, take = branch["inner"]
        expect(guard, ("&&", available, ("verify", ("operator*", var))))
        result(take, ("operator*", var), True)
    expect(init(merge, "merged"), ("project", "source", "this.exported", "output"))
    guard, take = accept["inner"]
    wire = ("operator*", "merged")
    expect(guard, ("&&", ("&&", ("merged.operator bool",),
            ("||", ("operator==", wire, "output"), ("balancedStyles", wire))), ("verify", wire)))
    result(take, wire, True)
    guard, miss = stop["inner"]
    expect(guard, ("||", ("operator==", "this.visible.text", "text"), ("!", ("balancedStyles", "output"))))
    result(miss, "output", False)
    expect(init(builder, "additions"), "source")
    expect(init(loop["inner"][1], "__range2"), ("changes", "source", "output"))
    only, = loop["inner"][-1]["inner"]
    guard, miss = only["inner"]
    expect(guard, ("||", "change.removed", ("!", ("additions.replace", "change.before", "0",
            ((("construct", "QStringView", "output"), "sliced"), "change.after", "change.added"), "default"))))
    result(miss, "output", False)
    expect(init(commit, "expanded"), ((("move", "additions"), "commit"),))
    guard, take = last["inner"]
    expect(guard, ("&&", "expanded", ("verify", ("operator*", "expanded"))))
    result(take, ("operator*", "expanded"), True)
    result(fallback, "output", False)
    return predicate


def cells(body):
    empty = ("defaultValue", "std::optional<QString>")
    changes, replacements, flags, prepare, offer, done = body
    expect(init(changes, "changes"), ("this.bodyBaseline.edits", "live"))
    expect(init(replacements, "replacements"), ("defaultValue", "QString"))
    checked([(n["name"], expr(n["inner"][0])) for n in flags["inner"]] ==
            [("escaped", False), ("protectWhitespace", False)], "cell flags")
    value, doc, table, after, added, append = prepare["inner"][-1]["inner"]
    expect(init(value, "value"), ("live.mid", "change.after", "change.added"))
    expect(init(doc, "doc"), ("this.page.document",))
    start, present, inside = table["inner"]
    expect(init(start, "table"), ((("construct", "QTextCursor", ("doc.findBlock", "change.after")), "currentTable"),))
    expect(present, "table")
    cell, valid, safe, escaped, whitespace, assign = inside["inner"]
    expect(init(cell, "cell"), ("table.cellAt", "change.after"))
    checked(early(valid, empty) == ("!", ("cell.isValid",)), "cell bounds")
    expect(init(safe, "safe"), ("encodeCellText", "cell", "change.after", "value", "default"))
    expect(escaped, ("|=", "escaped", ("operator!=", "safe", "value")))
    expect(whitespace, ("|=", "protectWhitespace", ("&&", ("operator!=", "safe", "value"),
            ((("value.trimmed",), "isEmpty"),))))
    expect(assign, ("operator=", "value", ("move", "safe")))
    expect(after, ("=", "change.after", ("replacements.size",)))
    expect(added, ("=", "change.added", ("value.size",)))
    expect(append, ("operator+=", "replacements", "value"))
    condition, block = offer["inner"]
    expect(condition, ("||", "escaped", (">", ("changes.size",), "1")))
    raw, stop, encoded = block["inner"]
    expect(raw["inner"][0], ("!", "protectWhitespace"))
    original, literal = raw["inner"][1]["inner"]
    expect(init(original, "original"), ("this.bodyBaseline.edits", "live"))
    checked(early(stop, empty) == ("!", "escaped"), "no encoded retry")
    for loop, data, edits in [(literal, "live", "original"), (encoded, "replacements", "changes")]:
        seq = strip(loop["inner"][1]["inner"][0]["inner"][-1])
        checked(seq["kind"] == "CXXStdInitializerListExpr", "cell insertion cuts")
        expect(seq["inner"][0], ("fields", False, True))
        attempt, take = loop["inner"][-1]["inner"]
        expect(init(attempt, "result"), ("this.bodyBaseline.splice", "this.markdown", data, "map",
                edits, "right", ("&", "proposal")))
        checked(early(take, "result") == ("&&", ("result.operator bool",),
                ("this.rendersAsEdited", ("operator*", "result"), "exported")), "cell replay")
    returned(done, empty)


def resolve(steps, literal, body=None):
    cells(literal)
    expect(init(steps[13], "literalCells"), ("if", ("cells.operator bool",),
           ("this.literalCellSource", "map", "text", "exported", "cellProposal"), ("rect",)))
    node = init(steps[15], "projected")
    for name, condition in [
        ("literalCells", ("literalCells.operator bool",)),
        ("structural", ("structural.operator bool",)),
        ("sibling", ("&&", ("sibling.operator bool",),
                     ("this.rendersAsEdited", ("operator*", "sibling"), "exported"))),
        (None, ("&&", ("operator==", "this.bodyBaseline.exported", "exported"),
                     ("this.rendersAsEdited", "this.markdown", "exported")))]:
        cond, selected, node = strip(node)["inner"]
        expect(cond, condition)
        expect(selected, ("rect", ("operator*", name) if name else "this.markdown", True))
    call, old, live, export, mapping, verify = strip(node)["inner"]
    checked(list(map(expr, (call, old, live, export))) ==
            ["this.bodyBaseline.apply", "this.markdown", "text", "exported"], "basis and live text")
    for fn, expected in [(mapping, "map"), (verify, ("this.rendersAsEdited", "candidate", "exported"))]:
        statement, = strip(fn)["inner"][-1]["inner"]
        returned(statement, expected)
    save = init(steps[16], "saveBody")["inner"][-1]["inner"]
    guard = lower(expr(save[3]["inner"][0]), {
        "projected.exact": "(snd candidate)", "noTables": "noTables",
        ("operator==", "text", "this.bodyBaseline.visible.text"): "(equal text visible)",
        ("operator!=", "projected.source", "this.markdown"): "(negb (equal (fst candidate) source))"})
    if body is None:
        body = methods("document/sourceedit.h", "SourceEdit::Baseline", {"apply": 5})["apply"]
    direct = baseline(body)
    return PROGRAM.replace("@direct@", direct).replace("@guard@", guard)


PROGRAM = """
Record Attempts := attempts {
  leftCut:option Text; rightCut:option Text; merged:option Text;
  balanced:Text->bool; insertionsOnly:bool; expanded:option Text
}.
Definition Offer := (Text*bool)%type.
Definition tryWire (verify:Text->bool) (wire:option Text) (more:Offer) : Offer :=
 match wire with Some x=>if verify x then (x,true) else more | None=>more end.
Definition directOutput source previous visible text output noRuns := @direct@.
Definition baselineOffer source previous visible text output noRuns a (verify:Text->bool) : Offer :=
 if directOutput source previous visible text output noRuns then (output,verify output) else
 let miss:=(output,false) in
 let next:=if orb (equal visible text) (negb (balanced a output)) then miss else
    if insertionsOnly a then tryWire verify (expanded a) miss else miss in
 let merge:=match merged a with
  | Some x=>if orb (equal x output) (balanced a x) then tryWire verify (Some x) next else next
  | None=>next end in
 if equal visible text then merge else
 let right:=match leftCut a,rightCut a with
            | Some x,Some y=>if equal y x then None else Some y
            | _,r=>r end in
 tryWire verify (leftCut a) (tryWire verify right merge).
Record CellAttempts := cellAttempts {
  cellsMapped:bool; cellsValid:bool; escaped:bool; protect:bool; cellCount:nat;
  originalCut:bool->option Text; encodedCut:bool->option Text
}.
Definition checkedWire (verify:Text->bool) wire (rest:option Text) :=
 match wire with Some x=>if verify x then Some x else rest | None=>rest end.
Definition cellOffer c verify :=
 if andb (andb (cellsMapped c) (cellsValid c)) (orb (escaped c) (Nat.ltb 1 (cellCount c))) then
   let enc:=if escaped c then checkedWire verify (encodedCut c false)
                    (checkedWire verify (encodedCut c true) None) else None in
   if protect c then enc else checkedWire verify (originalCut c false)
                    (checkedWire verify (originalCut c true) enc)
 else None.
Record Basis := basis {
  sourceWire:Text; previousExport:Text; beforeText:Text; editText:Text; liveExport:Text;
  noSurvivors:bool; attemptsOf:Attempts; cellsOf:CellAttempts;
  currentRoot:bool; currentSize:bool; draftWire:option Text; siblingWire:option Text
}.
Definition projectBody (hit:Text->bool) b : Offer :=
 let old:=sourceWire b in let output:=liveExport b in
 match cellOffer (cellsOf b) hit with
 | Some x=>(x,true)
 | None=>match structuralSpelling (currentRoot b) (currentSize b) hit (draftWire b) with
   | Some x=>(x,true)
   | None=>tryWire hit (siblingWire b)
      (if andb (equal (previousExport b) output) (hit old) then (old,true) else
       baselineOffer old (previousExport b) (beforeText b) (editText b) output
                     (noSurvivors b) (attemptsOf b) hit)
   end end.
Definition stageable (candidate:Offer) (noTables:bool) text visible source := @guard@.
"""
