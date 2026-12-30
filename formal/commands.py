"""Projection of the editor's raw-slice and fence-language commands.

The body-owner lookup, Qt dialog and document identity are observations.
Derive the actual guards and accepted source coordinates. The preexisting
container writer is a different path, not a successful raw-slice command.
"""
if __package__:
    from .frames import methods, init, expect, early, returned, arrow
    from .resident import source_notification
    from .automatic import triggers
    from .draft import editor as draft_editor
    from .ime import trigger as ime_trigger
    from .viewport import expr, strip, checked, walk, lower, unique
else:
    from frames import methods, init, expect, early, returned, arrow
    from resident import source_notification
    from automatic import triggers
    from draft import editor as draft_editor
    from ime import trigger as ime_trigger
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
    returned(commit, ("&&",("edit.stage","next"),((("move","edit"),"commit"),("move","rich"))))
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
                     ("field.spelling","label"),"default"))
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
    _, _, capture, display, draft, source, rebind, note, finish, written = branch["inner"]
    expect(note, ("this.noteFenceEdit",("c.block",)))
    expect(finish, ("this.finishFenceWidths",))
    expect(init(capture,"projecting")["inner"][0], "this.page.history.projection")
    expect(display, ("c.mergeBlockFormat","f"))
    expect(draft, ("this.draft.invalidate",))
    expect(source, ("=","this.sourceMatchesSnapshot",False))
    expect(rebind, ("this.deferBodyExport","this.bodyBaseline.visible.text","default","default"))
    expect(written, ("this.page.history.markSerialized",("version","this.committed")))
    expect(highlight, ("this.applyCodeHighlighting",False,("defaultValue","const SyntaxColors"),"rows","default"))
    expect(context, ("this.updateContext",))
    return f"""Definition canOpen (loading sourceMode locked fenced:bool) := negb {entrance}.
Definition observed (editor liveDoc attached sameVersion loading sourceMode locked nullCursor fenced:bool)
  := {applicable}.
Definition canApply (confirmed unchanged afterChoice afterFlush:bool) := andb (negb {skip}) afterFlush."""


def code_rows(write, spell):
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
    expect(init(write[9],"width","qint64"), ("qAbs",fence))
    start, _, cond, step, block = write[11]["inner"]
    expect(init(start,"row"), "first")
    expect(cond, ("row.isValid",))
    expect(step, ("operator=","row",("row.next",)))
    choose, stop = block["inner"]
    tag, literal, _ = choose["inner"]
    expect(tag, fence)
    belongs, read, report, grow = literal["inner"]
    expect(belongs["inner"][0], ("!",("sameCodeBlock","first","row")))
    expect(init(read,"delimiter"), ("read",("row.text",)))
    expect(report, ("closers.include","delimiter"))
    expect(grow, ("=","width",("delimiter.enclosingWidth",("<",fence,"0"),"width")))
    expect(stop["inner"][0], ("operator==","row","last"))
    checked(stop["inner"][1]["kind"]=="BreakStmt","last owned row")
    returned(write[12],("this.spellVerbatim","g",("operator*","owner"),
             ("captureUnits",("first.document",),"g.start","g.length"),
             "width","trailing","leavesFence","closers"))
    expect(init(spell[0],"from"), ("+","owner.raw.first",("-","g.before","owner.body.first")))
    checked(list(map(expr,spell[3]["inner"]))==[
        ("supplyLF","owner.implicit",("!",("value.isEmpty",))),
        ("operator+=","value","10")],"empty fence supplies one LF")
    fence = "owner.fence"
    cond, report = spell[-2]["inner"]
    expect(cond, (">","width",("qAbs",fence)))
    checked(list(map(expr,report["inner"]))==[
            ("=","written.openingEnd","owner.openingEnd"),
            ("=","written.closingEnd","owner.closingEnd"),
            ("=","written.requiredWidth",("construct","int","width")),
            ("closers.include",("fields",("if",("<",fence,"0"),("-",("construct","int","width")),
                                         ("construct","int","width")),True))], "both fence ends")


def paragraph(m):
    source = methods("editor/formatting.h","Formatting",{"paragraphRange":1})["paragraphRange"]
    guard, left, right, start, stop, result = source
    checked(early(guard,("defaultValue","QTextCursor")) ==
            ("||",("c.isNull",),("c.hasComplexSelection",)), "single range only")
    block = (("c.document",),"findBlock")
    expect(init(left,"first"), (block,("c.selectionStart",)))
    expect(init(right,"last"), (block,("qMax",("c.selectionStart",),("-",("c.selectionEnd",),"1"))))
    expect(init(start,"range"), "first")
    expect(stop, ("range.setPosition",("-",("+",("last.position",),("last.length",)),"1"),"KeepAnchor"))
    returned(result, "range")
    for name, index, change in (("blockStyle",6,("this.changeBlockStyle","c","code","lang","input")),
                                ("heading",3,("this.changeHeading","c","level"))):
        issue, begin, mutate, end = m[name][index:index+4]
        expect(init(issue,"intent"), ("this.page.inputRange.bind", ("paragraphRange","c"),"default"))
        expect(begin, ("c.beginEditBlock",))
        expect(init(mutate,"insertion") if name=="blockStyle" else mutate, change)
        expect(end, ("c.endEditBlock",))
    a,z = m["changeBlockStyle"][1]["inner"]
    expect(a["inner"][0], ("c.selectionStart",))
    expect(z["inner"][0], ("qMax","start",("-",("c.selectionEnd",),"1")))
    return """Definition paragraphStop first lastWidth := first+lastWidth-1.
Definition lastSelected first stop := Nat.max first (stop-1)."""


def blank_command(m):
    # Check both call paths, the original value passed through the Qt
    # edit block, the two guards and the exact range of the commit.
    expect(m["blockStyle"][10],("this.finishBlockStyle","c","code","insertion"))
    dispatch=m["typeBlockPrefix"][17]["inner"][2]["inner"]
    assign,target,call=strip(dispatch[2]["inner"][2])["inner"]
    expect(assign,"operator=")
    expect(target,"insertion")
    fn,c,fence,language,face=strip(call)["inner"]
    expect(fn,"this.changeBlockStyle")
    expect(c,"c")
    expect(fence,"fence")
    expect(face,"input")
    checked([v["value"] for v in walk(language) if v["kind"]=="StringLiteral"]==['"language"'],"language group")
    expect(dispatch[3],("c.endEditBlock",))
    expect(dispatch[4]["inner"][2],("this.finishBlockStyle","c","fence","insertion"))
    style=m["changeBlockStyle"]
    expect(init(style[2],"first"),((("this.page.document",),"findBlock"),"start"))
    expect(init(style[4],"insertion"),("if",("&&",("&&","code","turnOn"),("!",("c.hasSelection",))),
          ("this.prepareBlock","first","lang",("lang.contains","96","default")),("rect",)))
    returned(style[-1],"insertion")
    base,guard,slot,missing,value,plan=m["prepareBlock"]
    expect(init(base,"base"),"this.bodyBaseline.visible")
    extent=("!=",("base.text.size",),("-",((("this.page.document",),"characterCount"),),"1"))
    denied=lower(early(guard,("defaultValue","Insertion")),{
       ("!=",("row.length",),"1"):"(negb empty)",("this.bodyBasis.operator bool",):"bound",
       ("sameSnapshot",(arrow("this.bodyBasis","text"),),"this.markdown"):"same",
       ("this.html.isEmpty",):"plain",("this.pendingSection.operator bool",):"busy",
       "this.projectedDraft":"projected","this.page.linkPage":"link",("base.intact",):"intact",
       extent:"(negb sized)"})
    expect(init(slot,"slot"),("this.bodyOwners.blankSite","row","this.markdown"))
    checked(early(missing,("defaultValue","Insertion"))==("!",("slot.operator bool",)),"bound site")
    expect(init(value,"value"),("operator+",("operator+",arrow("slot","leading"),
           ("encode",("defaultValue","const QString"),"lang","wave")),arrow("slot","trailing")))
    returned(plan,("construct","BlockInsertion",("fields","row","this.markdown",arrow("slot","at"),"value")))
    test,publish=m["finishBlockStyle"][0]["inner"]
    expect(test,("insertion.operator bool",))
    expect(publish,("this.publishBlock",("operator*","insertion")))
    base,guard,issue,invalidate,retire,bind,remember,clear,notify=m["publishBlock"]
    expect(init(base,"base"),"this.bodyBaseline.visible")
    stale=lower(early(guard,None),{("insertion.row.isValid",):"valid",
         ("!=" ,("insertion.row.document",),("this.page.document",)):"(negb attached)",
         ("sameSnapshot","insertion.basis","this.markdown"):"current",
         ("base.intact",):"retained",extent:"(negb aligned)"})
    checked(early(issue,None)==("!",("this.publishSlice","insertion.at","insertion.at","insertion.value","default")),
            "the same insertion point and spelling must reach Edit")
    expect(invalidate,("this.draft.invalidate",))
    expect(retire,("=","this.sourceMatchesSnapshot",False))
    expect(bind,("this.deferBodyExport","base.text","default","default"))
    expect(remember,("this.page.history.markSerialized",("version","this.committed")))
    expect(clear,("=","this.contentDirty",False))
    site=methods("editor/bodyowners.h","Logical::BodyOwners",{"blankSite":2})["blankSite"]
    take,front,frame,emit=site[-4:]
    expect(init(take,"reused"),("construct","int",("gapPrefix","frame","left",("-","high","low"))))
    count,lf=init(front,"leading")["inner"]
    expect(count,("-",("if","frame","1","left"),"reused"))
    expect(lf,"10")
    expect(frame["inner"][0],"frame")
    checked(any(n.get("name")=="toString" for n in walk(frame)) and
            any(n.get("referencedDecl",{}).get("name")=="tableContinuation" for n in walk(frame)),
            "frame continuation")
    checked([x["value"] for x in walk(frame) if x.get("kind")=="StringLiteral"]==['u"\\n\\n"'],
            "two physical breaks after the frame marker")
    returned(emit,("construct","BlockSite",("fields",("+","low","reused"),"leading",
        ("rect",("qMax","0",("-","right",("-",("-","high","low"),"reused"))),"10"))))
    return f"""Require FenceWriter MarkupProgram.
Definition blankAdmission (empty bound same plain busy projected link intact sized:bool) :=
  negb {denied}.
Definition blankCurrent (valid attached current retained aligned:bool) := negb {stale}.
Definition blankWire available left right (frame:bool) continuation lang wave :=
 let used:=MarkupProgram.gapPrefix frame left available in
 let lead:=FenceLexer.copies ((if frame then 1 else left)-used) LF++
             (if frame then continuation++[LF]++[LF] else []) in
 let trail:=FenceLexer.copies (right-(available-used)) LF in
 (lead++FenceWriter.encode [] lang wave)++trail.
Definition blankCall limit s low available left right frame continuation lang wave :=
 let used:=MarkupProgram.gapPrefix frame left available in
 insertAt limit s (low+used) (blankWire available left right frame continuation lang wave)."""


def terminal(m):
    gate, note = m["describeBodyInput"][5]["inner"]
    expect(gate, ("&&",("gap.operator bool",),("emptyOwner",(">=",("this.bodyOwners.terminal",),"0"),
           ("base.text.size",),arrow("gap","before"),arrow("gap","start"),arrow("gap","removed"))))
    expect(note, ("base.runs.noteTerminal",("operator*","gap")))
    method = m["publishTerminal"]
    expect(init(method[1],"point"), ("this.bodyOwners.terminal",))
    expect(init(method[-3],"candidate"), ((("construct","QString","this.markdown"),"insert"),"point","added"))
    checked(early(method[-2],False)==("!",("this.rendersAsEdited","candidate","exported")),
            "only a stable equivalent spelling can supply the value")
    ret, = method[-1]["inner"]
    op, lo, hi, value, rich = expr(ret)
    checked(method[-1]["kind"]=="ReturnStmt" and (op,value,rich)==("this.publishSlice","added","rich"),
            "publish exactly the new markup at the issued point")
    lower = {"point":"point"}
    return f"""Definition insertAt limit s point value :=
  publishSlice limit s (Offset {lower[lo]}) (Offset {lower[hi]}) value."""


def extract_commands():
    m = methods("editor/editor.h", "Editor", {"Editor":0,"publishSlice":4,"publishLanguage":2,"codeActions":0,
                                             "publishTerminal":3,
                                             "blockStyle":2,"heading":1,"changeBlockStyle":4,
                                             "writeVerbatim":3,"spellVerbatim":7,"recordedSpelling":5,
                                             "finishFenceWidths":0,"prepareBlock":3,"publishBlock":1,
                                             "finishBlockStyle":3,
                                             "pasteSourceRows":1,"prepareFenceProjection":4,
                                             "typeDelimiter":1,"typeBlockPrefix":1,"typeEmphasis":2,
                                             "typeTask":1,"insertRule":1,"inputRun":2,"commitMarkup":2,
                                             "buildMarkdownCursorMap":4,"wirePageDocument":1,
                                             "finishFormula":4,"canInsertFormula":1,"setReadOnly":2,
                                             "noteFenceDependency":2,"describeBodyInput":1,"sourceBoundary":3,
                                             "installFenceProjection":3,"reconcileFences":0})
    m.update(methods("editor/editor.h","Editor::PendingDelimiter",{"matches":2}))
    source_notification(m["Editor"])
    ime_trigger(m)
    draft_editor(m)
    code_rows(m["writeVerbatim"],m["spellVerbatim"])
    finish_widths(m["finishFenceWidths"])
    return "\n".join(["From Corelib Require Import Lists.ListDef.",
                      "Require Import EditRender Kernel StringEditor Native KeptRuns FenceProgram.",
                      source_slice(m["publishSlice"]),paragraph(m),terminal(m),blank_command(m),
                      publish_language(m["publishLanguage"]),
                      dialog(m["codeActions"]),final_writes(m["recordedSpelling"]),
                      fence_scope(m), projection(m), triggers(m), ""])
def finish_widths(b):
    groups, _, collect, _, order, _, _, _, _, writes, _, issue = b
    expect(init(groups,"groups"),("exchange","this.editedFences",("defaultValue","QSet<unsigned long long>")))
    lookup, guard, edges = collect["inner"][-1]["inner"]
    expect(init(lookup,"pair"),("this.bodyOwners.extended","group"))
    expect(guard["inner"][0],("!","pair"))
    checked(guard["inner"][1]["kind"]=="ContinueStmt","unbound fences own no cuts")
    sites = unique(x for x in walk(edges) if x.get("kind")=="CXXStdInitializerListExpr")
    expect(unique(sites["inner"]),("fields","pair.opener","pair.closer"))
    advance, append = edges["inner"][-1]["inner"]
    expect(advance,("+=","edge.first","pair.minimum"))
    expect(append["inner"][0],("<","edge.first","edge.last"))
    expect(append["inner"][1],("cuts.append","edge"))
    checked(any(n.get("opcode")==">" and [expr(x) for x in n["inner"]]==["a.first","b.first"]
                for n in walk(order)),"reverse order cuts")
    delta = ("-","edge.last","edge.first")
    grant, remove = writes["inner"][-1]["inner"]
    expect(grant,("command.replace","edge.first",delta,"0"))
    expect(remove,("next.remove","edge.first",delta))
    expect(issue["inner"][0],("&&",("edit.stage","next"),((("move","edit"),"commit"),"this.html")))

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

def fence_scope(m):
    # The range used to reparse may grow in either direction. In the
    # spelling writer both actual arguments must stay at their input sites.
    p = m["pasteSourceRows"]
    read = lambda var: (arrow(var,"raw"),"first")
    stop = (arrow("z","raw"),"last")
    before = ("this.markdown.mid",read("a"),("-","from",read("a")))
    after = ("this.markdown.mid","to",("-",stop,"to"))
    expect(init(p[8],"target"),"this.page")
    expect(p[9], ("this.flushContent",False))
    for guard in (p[10],p[25]):
        checked(early(guard,True)==("||",("!",("target.current",)),("this.inSource",)),
                "flush or projection cannot retarget a paste")
    cuts = p[15]["inner"]
    checked([(c["name"],expr(c["inner"][0])) for c in cuts] == [
        ("from",("this.sourceBoundary","first",("operator*","a"),("c.selectionStart",))),
        ("to",("this.sourceBoundary","last",("operator*","z"),("c.selectionEnd",)))],
        "two independent source cuts")
    expect(init(p[17],"joined"),("operator+",("operator+",before,"payload"),after))
    loop = p[19]["inner"]
    expect(loop[1]["inner"][0]["inner"][-1],((("construct","QStringView","joined"),"tokenize"),"10"))
    expect(loop[-1], ("candidates.include",("read","line")))
    expect(init(p[20],"other"), ("this.blockSummary.affectedOpener","first","candidates"))
    expand = p[21]["inner"][1]["inner"][2]
    expect(expand, ("joined.prepend",((("construct","QStringView","this.markdown"),"sliced"),
            read("owner"),("-",read("a"),read("owner")))))
    expect(init(p[22],"change"), ("this.prepareFenceProjection","first","last",stop,"joined"))
    checked(early(p[27],False)==("!",("this.publishSlice","from","to","payload","default")),
            "analysis bounds cannot expand source permissions")
    expect(p[28], ("this.installFenceProjection",("operator*","change"),("fields","caret","caret"),("&","previous")))
    extension = m["prepareFenceProjection"][2]["inner"][-1]["inner"]
    expect(extension[5], ("operator+=","joined",((("construct","QStringView","this.markdown"),"sliced"),
           "sourceEnd",("-",arrow("edge","sourceEnd"),"sourceEnd"))))
    expect(extension[7], ("=","sourceEnd",arrow("edge","sourceEnd")))
    expect(init(m["noteFenceDependency"][0],"first"),
           ("this.blockSummary.affectedOpener","witness","closers"))
    issue, note = m["describeBodyInput"][9:11]
    expect(init(issue,"writing"), ("if", ("&&",("verbatim","first"),("!","grid")),
            ("this.writeVerbatim",("operator*","gap"),"first","closers"),("rect",)))
    expect(note["inner"][1], ("this.noteFenceDependency","first","closers"))
    return """
Definition parseWindow (leftExtension localBefore payload localAfter rightExtension:Text) :=
  leftExtension ++ ((localBefore ++ payload) ++ localAfter) ++ rightExtension.
Definition publishPayload limit s first last payload :=
  publishSlice limit s (Offset first) (Offset last) payload.
"""

def extract_dependencies():
    # Shortest opener summaries and the payload maxima have the same
    # lane order. Empty lanes cannot match the sentinel of an empty tree.
    capture = methods("document/fenceboundary.h","RawCode::Closers",{"include":1})["include"]
    test, width, add = capture
    checked(early(test,None)==("||",("!","b.bare"),("==","b.marker",("min",))), "bare marker only")
    negative = ("<","b.marker","0")
    expect(init(width,"width"), ("operator[]","this.widest",negative))
    expect(add, ("=","width",("construct","int",("longestCloser","width",
                 ("if",negative,("-","b.marker"),"b.marker")))))
    branch = methods("editor/blocksummary.h","Logical::BlockSummary",{"affectedOpener":2})["affectedOpener"]
    call, tree, start, low, check = init(branch[1],"n")["inner"]
    checked(list(map(expr,[call,tree,start,low]))==["firstMatching","this.tree","0","0"],
            "start at the first unpaired row")
    loop, no = strip(check)["inner"][-1]["inner"]
    kind, _, guard, step, body = loop["inner"]
    expect(init(kind,"kind"),"0")
    expect(guard,("<","kind","2"))
    expect(step,("++","kind"))
    value, match = body["inner"]
    expect(init(value,"width"),("operator[]","added.widest","kind"))
    condition, accept = match["inner"]
    checked(condition["opcode"]=="&&","threshold guard")
    limits, possible = condition["inner"]
    expect(limits,("&&",(">=","width","3"),("<","width",("max",))))
    predicate, member, rhs = strip(possible)["inner"]
    expect(predicate,"openerHere")
    checked(strip(member)["name"]=="shortest" and
            list(map(expr,strip(member)["inner"][0]["inner"]))==["s.fence","kind"],
            "query the same marker family")
    expect(rhs,"width")
    returned(accept,True)
    returned(no,False)
    checked(early(branch[2],("defaultValue","QTextBlock"))==
            ("||",("<","n","0"),(">=","n",("at.blockNumber",))), "only earlier ranks")
    return """Require Import EditRender Kernel IndexedRows.
Definition register (w:Widths) (x:option Marker) : Widths :=
  match x with
  | None=>w
  | Some m=>if bare m then
       if tilde m then (fst w,longestCloser (snd w) (level m))
       else (longestCloser (fst w) (level m),snd w)
     else w
  end.
Definition threshold limit shortest width :=
  andb (andb (Nat.leb 3 width) (Nat.ltb width limit)) (openerHere shortest width).
Definition canReach limit (shortest added:Widths) :=
  orb (threshold limit (fst shortest) (fst added))
      (threshold limit (snd shortest) (snd added)).
"""

def projection(m):
    # A new selection made after typing belongs to the frame being
    # replaced. Never restore the collapsed cursor from the queued input.
    setup = m["reconcileFences"]
    expect(init(setup[-2],"anchor"), ("operator()","image",("cursor.anchor",)))
    _, change, points, previous = setup[-1]["inner"]
    expect(change, ("operator*","change"))
    expect(points, ("fields","anchor",("if",("cursor.hasSelection",),
                    ("operator()","image",("cursor.position",)),"anchor")))
    checked(strip(previous)["kind"]=="CXXNullPtrLiteralExpr","dependent projection")
    draw = m["installFenceProjection"]
    expect(init(draw[10],"selection"), ("from",("fields",("c.anchor",),("c.position",)),"default"))
    live = ("-",("doc.characterCount",),"1")
    expect(init(draw[11],"located"), ("selection.apply",("fields",("fields","at",("+","at","priorUnits")),
           ("-",(arrow("part","characterCount"),),"1")),live,"interior"))
    output = draw[-1]["inner"][6]
    gate, apply = output["inner"]
    expect(gate, ("&&","located",((("selection.endpoints",),"valid"),live)))
    checked(list(map(expr, apply["inner"][1:]))==[
        ("end.setPosition","selection.anchor.offset","default"),
        ("end.setPosition","selection.focus.offset","KeepAnchor"),
        ("this.page.setTextCursor","end")], "both endpoints in the actual selection")

    # Source offsets are relative to their bound input line. Negative
    # Qt sentinels become None. Hidden markup can split adjacent offsets,
    # but neither an unmapped unit nor a repeated offset is a new seam.
    guard, idx, length, literal, _, check, first, last, offsets, done = m["sourceBoundary"]
    neg = ("-","1")
    tests = ("!",("b.isValid",))
    for test in [("!=","owner.body.first",("b.position",)),("<","pos",("b.position",)),
                 (">","pos","owner.body.last"),("<","owner.raw.first","0"),
                 ("<","owner.raw.last","owner.raw.first"),(">","owner.raw.last",("this.markdown.size",))]:
        tests = ("||",tests,test)
    checked(early(guard,neg)==tests,"source ownership bounds")
    expect(init(idx,"index"),("-","pos",("b.position",)))
    expect(init(length,"length"),("-","owner.raw.last","owner.raw.first"))
    checked(early(literal,("if",("&&",("<=","index","length"),
            ("==",("-",("b.length",),"1"),"length")),("+","owner.raw.first","index"),neg)) ==
            ("verbatim","b"), "verbatim offset")
    checked(early(check,neg)==("||",(">","index",("map.plain.size",)),
                                ("operator!=","map.plain",("b.text",))) and
            early(first,"owner.raw.first")==("!","index") and
            early(last,"owner.raw.last")==("==","index",("map.plain.size",)), "line edges")
    checked([(x["name"],expr(x["inner"][0])) for x in offsets["inner"]] == [
        ("at",(("map.at","index"),"first")),
        ("prior",(("map.at",("-","index","1")),"last"))], "outside edges of adjacent tokens")
    returned(done, ("if",("&&",("&&",(">=","prior","0"),("<","prior","at")),
                   ("<","at","length")),("+","owner.raw.first","at"),neg))
    return """
Definition innerBoundary base length (prior at_:option nat) :=
  match prior,at_ with
  | Some p, Some q =>
      if andb (Nat.ltb p q) (Nat.ltb q length) then Some (base+q) else None
  | _,_=>None
  end.
"""
