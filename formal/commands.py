"""Projection of the editor's raw-slice and fence-language commands.

The body-owner lookup, Qt dialog and document identity are observations.
Derive the actual guards and accepted source coordinates. The preexisting
container writer is a different path, not a successful raw-slice command.
"""
if __package__:
    from .frames import methods, init, expect, early, returned, arrow
    from .viewport import expr, strip, checked, walk, lower, unique
else:
    from frames import methods, init, expect, early, returned, arrow
    from viewport import expr, strip, checked, walk, lower, unique


def source_slice(stmts):
    guard, decl, initial, runs, update, draft, edit, commit = stmts
    delta = ("-", "stop", "first")
    old, new = ("this.markdown.size",), ("value.size",)
    bounds = ("||", ("||", ("<","first","0"), ("<","stop","first")),
              ("!", ("spliceable",old,"first",delta,new,("-",("max",),"1"))))
    for index in ("first","stop"):
        bounds = ("||", bounds, ("!", ("boundary","this.markdown",index)))
    checked(early(guard, False) == bounds, "raw slice bounds and source seams")
    expect(init(decl,"command"), ("defaultValue","SourceFormat::Origins"))
    expect(initial, ("operator=","command.text","this.markdown"))
    assignment, target, initial = strip(runs)["inner"]
    expect(assignment, "operator=")
    expect(target, "command.runs")
    values = unique(n for n in walk(initial) if n.get("kind") == "CXXStdInitializerListExpr")
    expect(unique(values["inner"]), ("fields",("fields","0","0",("construct","int",old))))
    expect(update, ("command.replace","first",delta,new))
    expect(init(draft,"next"), ((("construct","QString","this.markdown"),"replace"),"first",delta,"value"))
    begin, doc, source, extent, raw = init(edit,"edit")["inner"]
    checked(list(map(expr,[begin,doc,source,extent])) ==
            ["begin","this.committed","command",("next.size",)] and strip(raw)["kind"]=="CXXNullPtrLiteralExpr",
            "exclusive source coordinates")
    returned(commit, ("&&",("edit.stage","next"),((("move","edit"),"commit"),("defaultValue","QString"))))
    return """Definition publishSlice limit (s:Text) (first stop:Argument) value :=
  match first,stop with
  | Offset p,Offset z=>
    if orb (orb (orb (Nat.ltb z p) (negb (spliceable (length s) p (z-p) (length value) limit)))
                (negb (seam s p))) (negb (seam s z))
    then None else writtenSelection s p (z-p) (length value) (splice s p (z-p) value)
  | _,_=>None
  end."""


def publish_language(stmts):
    basis, owner, guard, start, end, missing, info, field, apply = stmts
    expect(init(owner,"owner"), ("this.bodyOwners.lineAt",("range.selectionStart",)))
    coords = arrow("owner","openingEnd")
    fresh = lower(early(basis,False), {"this.contentDirty":"dirty", ("this.html.isEmpty",):"plain",
        "this.page.linkPage":"link", ("this.bodyBasis.operator bool",):"bound",
        ("sameSnapshot",(arrow("this.bodyBasis","text"),),"this.markdown"):"same"})
    bad = lower(early(guard, False), {("owner.operator bool",):"found", arrow("owner","fence"):"fenced",
        ("!=", (arrow("owner","body"),"first"), ("range.selectionStart",)):"(negb begins)",
        ("<", coords, "0"):"negative", (">=",coords,("this.markdown.size",)):"outside"})
    expect(init(start,"start"), coords)
    expect(init(end,"end"), ("this.markdown.indexOf","10","start","default"))
    checked(early(missing,False)==("<","end","0"), "physical line")
    expect(init(info,"info"), ((("construct","QStringView","this.markdown"),"sliced"),
                              "start",("-","end","start")))
    expect(init(field,"field"), ("read","info"))
    returned(apply, ("this.publishSlice",("+","start","field.first"),("+","start","field.end"),
                     ("field.spelling","label")))
    return f"""Definition ownerSource (dirty plain link bound same:bool) := negb {fresh}.
Definition ownerLine (found fenced begins negative outside:bool) := negb {bad}.
Definition headerCall limit s start info label :=
  let '(leading,previous,tail,more):=field info in
  publishSlice limit s (Offset (start+length leading))
        (Offset (start+(length leading+length previous))) (spellLabel more label)."""


def dialog(stmts):
    first = next(n for n in walk(stmts[0]) if n.get("kind")=="LambdaExpr")
    (guard, weak, cursor, doc, revision, current, ok, _, _, old, _, value, _, choice,
     flush, verify, _, format_label, _, issued, project, highlight, context, _, _) = first["inner"][-1]["inner"]
    modes = {"this.loading":"loading", ("this.inSource",):"sourceMode", ("this.isReadOnly",):"locked"}
    entrance = lower(early(guard,None),{**modes,("code",((("this.page.textCursor",),"block"),)):"fenced"})
    expect(init(weak,"self"), "this")
    expect(init(cursor,"c"), ("this.codeRange",))
    expect(init(doc,"doc"), ("c.document",))
    now = (arrow("doc","revision"),)
    expect(init(revision,"revision"), now)
    observe, = init(current,"current")["inner"][-1]["inner"]
    applicable = lower(expr(unique(observe["inner"])),{**modes,("self.operator bool",):"editor",
        ("doc.operator bool",):"liveDoc", ("operator==","doc",("this.page.document",)):"attached",
        ("==","revision",now):"sameVersion", ("c.isNull",):"nullCursor", ("code",("c.block",)):"fenced"})
    expect(init(ok,"ok"), False)
    expect(init(old,"old"), ((("c.blockFormat",),"stringProperty"),"BlockCodeLanguage"))
    get = init(value,"lang")
    checked(any(n.get("referencedDecl",{}).get("name")=="getItem" for n in walk(get)), "choice dialog")
    invocation = ("operator()","current")
    skip = lower(early(choice,None), {"ok":"confirmed",("operator==","lang","old"):"unchanged",
                                      invocation:"afterChoice"})
    expect(flush, ("this.flushContent",False))
    checked(early(verify,None)==("!",invocation), "second freshness check")
    expect(format_label, ("f.setProperty","BlockCodeLanguage","lang"))
    expect(init(issued,"published"), ("this.publishLanguage","c","lang"))
    success, branch, _ = project["inner"]
    expect(success,"published")
    _, _, capture, display, draft, source, rebind, written = branch["inner"]
    expect(init(capture,"projecting")["inner"][0], "this.page.history.projection")
    expect(display, ("c.mergeBlockFormat","f"))
    expect(draft, ("this.draft.invalidate",))
    expect(source, ("=","this.sourceMatchesSnapshot",False))
    expect(rebind, ("this.deferBodyExport","this.bodyBaseline.visible.text","default"))
    expect(written, ("this.page.history.markSerialized",("version","this.committed")))
    expect(highlight, ("this.applyCodeHighlighting",False,("defaultValue","const SyntaxColors"),"rows","default"))
    expect(context, ("this.updateContext",))
    return f"""Definition canOpen (loading sourceMode locked fenced:bool) := negb {entrance}.
Definition observed (editor liveDoc attached sameVersion loading sourceMode locked nullCursor fenced:bool)
  := {applicable}.
Definition canApply (confirmed unchanged afterChoice afterFlush:bool) := andb (negb {skip}) afterFlush."""


def code_rows(write):
    """Verify the production paths that compute the two width folds."""
    if __package__:
        from .viewport import editor_declaration
    else:
        from viewport import editor_declaration
    f = editor_declaration("../document/markdownblocks.h", "Markdown::BlockWriter::delimiter",
                           "CXXMethodDecl", "delimiter")
    _, _, _, tilde, width, loop, result = unique(
        v for v in f["inner"] if v["kind"] == "CompoundStmt")["inner"]
    expect(init(tilde,"tilde"), ("||",("hint.startsWith","126","default"),
                                ("language.contains","96","default")))
    expect(init(width, "width", "qint64"), "3")
    start, _, cond, step, block = loop["inner"]
    expect(init(start,"b"), "first")
    expect(cond, ("||",("operator==","b","first"),("continuesFence","first","b")))
    expect(step, ("operator=","b",("b.next",)))
    read, grow = block["inner"]
    expect(init(read,"boundary"), ("read",("b.text",)))
    expect(grow, ("=","width",("boundary.enclosingWidth","tilde","width")))
    returned(result, ("rect","width",("if","tilde","126","96")))

    fence = arrow("owner","fence")
    expect(init(write[8],"width","qint64"), ("qAbs",fence))
    start, _, cond, step, block = write[10]["inner"]
    expect(init(start,"row"), "first")
    expect(cond, ("row.isValid",))
    expect(step, ("operator=","row",("row.next",)))
    choose, stop = block["inner"]
    tag, literal, _ = choose["inner"]
    expect(tag, fence)
    belongs, read, grow = literal["inner"]
    expect(belongs["inner"][0], ("!",("sameCodeBlock","first","row")))
    expect(init(read,"delimiter"), ("read",("row.text",)))
    expect(grow, ("=","width",("delimiter.enclosingWidth",("<",fence,"0"),"width")))
    expect(stop["inner"][0], ("operator==","row","last"))
    checked(stop["inner"][1]["kind"]=="BreakStmt","last owned row")
    expect(init(write[11],"from"), ("+",(arrow("owner","raw"),"first"),
                                   ("-","g.before",(arrow("owner","body"),"first"))))
    expect(init(write[12],"value"), ("captureUnits",("first.document",),"g.start","g.length"))
    checked(list(map(expr,write[15]["inner"]))==[
        ("supplyLF",arrow("owner","implicit"),("!",("value.isEmpty",))),
        ("operator+=","value","10")],"empty fence supplies one LF")
    cond, report = write[-2]["inner"]
    expect(cond, (">","width",("qAbs",fence)))
    checked(list(map(expr,report["inner"]))==[
            ("=","written.openingEnd",arrow("owner","openingEnd")),
            ("=","written.closingEnd",arrow("owner","closingEnd")),
            ("=","written.requiredWidth",("construct","int","width"))], "both fence ends")


def extract_commands():
    m = methods("editor/editor.h", "Editor", {"publishSlice":3,"publishLanguage":2,"codeActions":0,
                                             "writeVerbatim":2,"recordedSpelling":5})
    code_rows(m["writeVerbatim"])
    return "\n".join(["Require Import EditRender Kernel StringEditor Native KeptRuns FenceProgram.",
                      source_slice(m["publishSlice"]),publish_language(m["publishLanguage"]),
                      dialog(m["codeActions"]),final_writes(m["recordedSpelling"]), ""])
def final_writes(b):
    """Observe collection and sealing in the very same list. A terminal
    paragraph is not a decoration of the last delimiter character."""
    changes = arrow("snapshot","changes")
    append = (changes,"append")
    size = ("markdown.size",)
    _, basis, _, _, _, feeds, _, collect, _, _, _, widen, _, _, outside, _, visit, tail, limit, _, sealed, *rest = b
    expect(basis, ("operator=", (arrow("snapshot","origins"),"text"), "markdown"))
    expect(init(feeds,"terminalFeeds"), "0")
    _, _, put, feed, growth, ok = init(collect,"put")["inner"][-1]["inner"]
    expect(put,(append,("fields","writing.first","removed","writing.source")))
    expect(feed,("=","terminalFeeds",("qMax","terminalFeeds","writing.appendFeeds")))
    returned(ok,True)
    sites = unique(x for x in walk(growth) if x.get("kind") == "CXXStdInitializerListExpr")
    expect(unique(sites["inner"]),("fields","writing.openingEnd","writing.closingEnd"))
    loop, sort = widen["inner"][1]["inner"]
    expect(loop["inner"][-1]["inner"][-1],(append,("fields","at","0",("rect","extra","marker"))))
    sort_name, first, last, order = sort["inner"]
    expect(sort_name,"stable_sort")
    expect(first,((changes,"begin"),))
    expect(last,((changes,"end"),))
    comparison = order["inner"][-1]["inner"][0]["inner"][0]
    checked(comparison.get("opcode")=="<" and
            [(expr(x["inner"][0]),x["member"]) for x in comparison["inner"]] ==
            [("a","first"),("b","first")], "order writes on the source")
    checked(list(map(expr,outside["inner"])) == ["terminalFeeds",
        (append, ("fields",("construct","int",size),"0",("rect","terminalFeeds","10")))],
        "paragraph after all structural writes")
    expect(visit["inner"][1]["inner"][0]["inner"][-1], ("as_const",changes))
    permit, retained, fits, _, emitted, copied = visit["inner"][-1]["inner"]
    empty = ("defaultValue","Frozen")
    checked(early(permit,empty)==("!",("permits","copied",size,"change.first","change.removed")),
            "monotone original positions")
    expect(init(retained,"keep"),("-","change.first","copied"))
    room = ("-","limit","emitted")
    checked(early(fits,empty)==("||",(">","keep",room),(">",("change.inserted.size",),("-",
            room,"keep"))), "output capacity before addition")
    checked(emitted["opcode"]=="+=" and list(map(expr, emitted["inner"]))==["emitted",
            ("+","keep",("construct","int",("change.inserted.size",)))], "advance output")
    expect(copied,("=","copied",("+","change.first","change.removed")))
    expect(init(tail,"tail"),("-",("construct","int",size),"copied"))
    checked(early(limit,empty)==(">","tail",room), "output suffix capacity")
    expect(sealed,("=",arrow("snapshot","size"),("+","emitted","tail")))
    return """Fixpoint postscript p value :=
  match p with
  | Tail r => Change r nil value (Tail nil)
  | Change k x y rest=>Change k x y (postscript rest value)
  end.
Definition fieldRoom limit emitted keep added :=
  andb (Nat.leb keep (limit-emitted)) (Nat.leb added (limit-emitted-keep)).
Fixpoint outputSize limit emitted p :=
  match p with
  | Tail r=>if Nat.leb (length r) (limit-emitted) then Some (emitted+length r) else None
  | Change k _ value rest=>
    if fieldRoom limit emitted (length k) (length value)
    then outputSize limit (emitted+(length k+length value)) rest else None
  end."""
