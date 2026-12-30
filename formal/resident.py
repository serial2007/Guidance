"""Extract the source-window invalidation and receipt protocol.

The span scanner reports dependencies. We check the tested fields here;
their completeness for every Markdown construct is a separate obligation.
"""
if __package__:
    from .frames import methods, init, expect, early, returned, checked
    from .viewport import editor_declaration, unique, expr, strip, walk
else:
    from frames import methods, init, expect, early, returned, checked
    from viewport import editor_declaration, unique, expr, strip, walk


def source_notification(constructor):
    # One connection. Do not move the invalidation to blockCountChanged:
    # a second contentsChange observer can already read the affected rows.
    notification = unique(line for line in constructor if any(
        n.get("kind") == "MemberExpr" and n["name"] == "invalidateSyntax" for n in walk(line)))
    connect, sender, signal, receiver, callback, mode = strip(notification)["inner"]
    document = ("this.source.document",)
    expect(connect, "connect")
    expect(sender, document)
    expect(signal, ("&", "contentsChange"))
    expect(receiver, "this")
    expect(mode, "default")
    guard, switch, pair, change, publish, *_ = strip(callback)["inner"][-1]["inner"]
    checked(early(guard, None) == ("||", ("&&", ("!", "removed"), ("!", "added")),
            ("this.sourceHistory.sourcePreviewOnly","pos","removed","added")), "transient source preview")
    expect(switch, ("this.lastSwitch.reset",))
    expect(pair, ((("operator->", "this.outlinePair"), "checkRanks"),))
    expect(init(change, "change"), ("this.source.outlineIndex.change", document, "pos", "added"))
    unsafe, fallback, usable = publish["inner"]
    expect(unsafe, ("&&", "this.stagedSource", ("!", ("this.source.outlineIndex.canRestart", document))))
    enabled, disable = unique(fallback["inner"])["inner"]
    expect(enabled, ("this.source.syntaxWindow",))
    expect(disable["inner"][0], ("this.source.setSyntaxWindow", False))
    enabled, mark, _ = usable["inner"]
    expect(enabled, ("this.source.syntaxWindow",))
    expect(unique(mark["inner"]), ("this.source.invalidateSyntax",))


def cache():
    decl = editor_declaration("residentblocks.h", "Rendering::ResidentBlocks",
                              "ClassTemplateDecl", "ResidentBlocks")
    record = unique(d for d in decl["inner"] if d.get("completeDefinition"))

    def method(name):
        f = unique(d for d in record["inner"] if d.get("name") == name)
        return unique(x for x in f["inner"] if x["kind"] == "CompoundStmt")["inner"]

    rollover, = method("revoke")
    test, renew, increment = rollover["inner"]
    expect(test, ("==", "this.epoch", ("max",)))
    new, zero = renew["inner"]
    expect(new, ("=", "this.owner", ("make_shared",)))
    expect(zero, ("=", "this.epoch", "0"))
    expect(increment, ("++", "this.epoch"))
    for name in ("clear", "retain"):
        expect(method(name)[0], ("this.revoke",))
    reject, advance, changed, loop, result = method("mark")
    checked(early(reject, False) == ("||", ("||", ("<", "range.first", "0"),
            ("==", "work", "Clean")), (">=", "range.first", "range.end")), "resident range")
    expect(advance, ("this.revoke",))
    expect(init(changed, "changed"), False)
    returned(result, "changed")
    checked(loop["kind"] == "CXXForRangeStmt", "only resident slots")
    expect(unique(loop["inner"][1]["inner"])["inner"][0], "this.rows")
    condition, mark = loop["inner"][-1]["inner"]
    expect(condition, ("&&", ("contains", "range.first", "range.end", "index"),
                       ("!=", ("required", "slot.work", "work"), "slot.work")))
    assign, notify = mark["inner"]
    expect(assign, ("=", "slot.work", "work"))
    expect(notify, ("=", "changed", True))
    reject, put, ok = method("publish")
    checked(early(reject, False) == ("!", ("admit",
            ("&&", "this.owner", ("==", "ticket.owner", "this.owner")),
            ("==", "ticket.epoch", "this.epoch"),
            ("&&", (">=", "ticket.row", "0"), ("!=", "ticket.row", ("max",))))),
            "resident publication")
    assign, row, entry = put["inner"]
    expect(assign, "this.rows.insert_or_assign")
    expect(row, "ticket.row")
    expect(unique(entry["inner"]), ("fields", ("move", "value"), "Clean"))
    returned(ok, True)


def wiring():
    index = methods("editor/sourceoutline.h", "Logical::SourceOutline", {"splice": 3, "syntaxDamage": 0})
    after, _, _, _, splice, _, _, dependency, install, *_ = index["splice"]
    expect(init(after, "after"), ("count", "replacement"))
    expect(splice["inner"][0], ("!", ("this.spliceRanks", "at", "before",
           ("move", "replacement"), ("&", "a"), ("&", "around"))))
    fields = [(a+"."+b,) for b in ("named", "nativeLanguage")
              for a in ("incoming", "beforeState", "afterState")]
    fields += [("!=", "beforeState.state", "afterState.state"),
               ("operator!=", "beforeState.spans", "afterState.spans"),
               ("!=", "a.syntax.closers.pass", "b.syntax.closers.pass"),
               ("!=", "a.syntax.closers.found", "b.syntax.closers.found")]
    decision = fields[0]
    for field in fields[1:]:
        decision = ("||", decision, field)
    expect(init(dependency, "dependencies"), decision)
    expect(install, ("operator=", "this.damage",
                     ("afterSplice", ("count", "this.tree"), "at", "before", "after", "dependencies")))
    returned(unique(index["syntaxDamage"]), "this.damage")
    page = methods("editor/markdownsourceedit.h", "MarkdownSourceEdit",
                   {"invalidateSyntax": 0, "highlightRange": 2})
    when, update = unique(page["invalidateSyntax"])["inner"]
    expect(when, ("&&", "this.localSyntax", ("this.highlighted.mark",
           ("this.outlineIndex.syntaxDamage",), "Content")))
    expect(update, ((("this.viewport",), "update"),))
    loop = unique(n for n in page["highlightRange"] if n["kind"] == "ForStmt")
    dirty, branch = unique(loop["inner"][-1]["inner"])["inner"]
    expect(dirty, ("!=", ("this.highlighted.pending", ("b.blockNumber",)), "Clean"))
    _, ticket, paint, check = branch["inner"]
    expect(init(ticket, "ticket"), ("this.highlighted.request", ("b.blockNumber",)))
    expect(paint, ((("this.highlighter",), "rehighlightBlock"), "b"))
    test, recover = check["inner"]
    expect(test, ("!", ("this.highlighted.publish", "ticket", "default")))
    retry, stop = recover["inner"]
    expect(retry, ((("this.viewport",), "update"),))
    checked(stop["kind"] == "BreakStmt", "stop stale scan")


def extract_resident():
    cache()
    wiring()
    method = methods("editor/residentblocks.h", "Rendering::BlockRange", {"afterSplice": 5})
    wide, bounded = method["afterSplice"]
    checked(early(wide, ("fields", "0", "pastAll")) == "dependencies", "nonlocal damage")
    fields, start, test = expr(unique(bounded["inner"]))
    checked((fields, start) == ("fields", ("construct", "int", ("predecessor", "at"))),
            "previous row")
    _, same, end, rest = test
    checked(test[0] == "if" and same == ("==", "removed", "inserted")
            and rest == "pastAll", "shifted ranks")
    _, _, close = end
    checked(end[:2] == ("construct", "int") and close[0] == "successor"
            and close[1][:2] == ("+", "at") and close[2] == "count", "adjacent row")
    units = {"removed": "before", "inserted": "after"}[close[1][2]]
    return f"""Require Import Kernel ClockProgram.
Definition rangeOf (bound count pos before after:nat) (dependencies:bool) :=
  if dependencies then (0,bound)
  else (predecessor pos, if Nat.eqb before after then successor (pos+{units}) count else bound).
Definition advanceClock := nextTicket.
"""
