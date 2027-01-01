"""Check clipboard ownership, source MIME and delivery of text decisions."""
if __package__:
    from .viewport import editor_declaration, expr, unique, checked, walk, strip
else:
    from viewport import editor_declaration, expr, unique, checked, walk, strip


def statements(method):
    name = method.split("::")[-1]
    kind = "FunctionDecl" if method.startswith("EditorInput::") else "CXXMethodDecl"
    record = editor_declaration("writingpage.h", method, kind, name)
    return unique(s for s in record["inner"] if s["kind"] == "CompoundStmt")["inner"]


def var(stmt, word):
    item, = stmt["inner"]
    checked(item.get("name") == word, word)
    return item["inner"][-1]


def source_flavor():
    init, plain, formatted, result = statements("EditorInput::sourceMime")
    checked(var(init, "mime")["kind"] == "CXXNewExpr" and expr(plain) == ("mime.setText", "text"),
            "plain source selection")
    cond, call = formatted["inner"]
    target, media, payload = strip(call)["inner"]
    checked(expr(cond) == "markdown" and expr(target) == "mime.setData" and
            expr(payload) == ("text.toUtf8",) and
            unique(t for t in walk(media) if t["kind"] == "StringLiteral")["value"] == '"text/markdown"',
            "Markdown flavor")
    checked(result["kind"] == "ReturnStmt" and expr(result["inner"][0]) == "mime", "clipboard result")


def source_capture():
    body = statements("WritingPage::selectionPlainText")
    visit = unique(n for stmt in body for n in walk(stmt) if n.get("kind") == "LambdaExpr")
    span, source, all_rows, any_row, read, separator = visit["inner"][-1]["inner"]
    pair, = span["inner"]
    checked(pair["kind"] == "DecompositionDecl" and
            [n["name"] for n in pair["inner"] if n["kind"] == "BindingDecl"] == ["start", "end"]
            and expr(pair["inner"][0]) == "slice.text", "projected text span")
    checked(expr(var(source, "source")) == ("sourceLine", "b"), "literal classification")
    for assign, op, dest in ((all_rows, "&=", "value.onlySource"), (any_row, "|=", "value.hasSource")):
        checked(assign["opcode"] == op and tuple(map(expr, assign["inner"])) == (dest, "source"), dest)
    guard, literal, _formatted = read["inner"]
    command, = literal["inner"]
    test, append = command["inner"]
    checked(expr(guard) == ("||","source",("code","b")) and expr(test) == ("<", "start", "end") and
            expr(append) == ("operator+=", "result", ("captureUnits", "doc", "start", ("-", "end", "start"))),
            "source must bypass character formats")
    condition, append = separator["inner"]
    checked(expr(condition)=="slice.separator" and
            expr(append)==("operator+=","result",("if",("selection.columnBreak","b"),"9","10")),
            "cell and paragraph separators")


def check_pictures(steps,media):
    if __package__:
        from .frames import expect, early, returned
    else:
        from frames import expect, early, returned
    send=unique(s for s in steps if any(n.get("name")=="publish" for n in walk(s)))
    expect(send,("mime.publish","images","firstImage","fragmentDoc",
        ("&&",("!","oneImage"),("!",((("plain.trimmed",),"isEmpty"),)))))
    empty,choice,bundle=media["publish"]
    checked(early(empty,None)==("images.isEmpty",),"empty image offer")
    test,retain,single=choice["inner"]
    expect(test,("multiImagePreview",("images.size",)))
    expect(retain,("operator=","this.pictures","images"))
    png,pixels=single["inner"]
    fn,kind,value=strip(png)["inner"]
    expect(fn,"this.setData")
    checked(unique(n for n in walk(kind) if n["kind"]=="StringLiteral")["value"]=='"image/png"',
            "single PNG")
    expect(value,(("images.first",),"png"))
    expect(pixels,("this.setImageData",("first.operator QVariant",)))
    expect(bundle["inner"][0],("offerFiles",("images.size",),"mixed"))
    expect(bundle["inner"][1],("this.offerFiles","images","fragment","mixed"))
    _,offer,result=media["formats"]
    expect(offer["inner"][0],("!",("this.pictures.isEmpty",)))
    checked([n["value"] for n in walk(offer) if n["kind"]=="StringLiteral"]==
            ['"image/png"','"application/x-qt-image"'],"raster clients")
    returned(result,"offered")


def extract_clipboard():
    web=verify_input()
    source_flavor()
    source_capture()
    if __package__:
        from .frames import methods
    else:
        from frames import methods
    steps = statements("WritingPage::selectionMime")
    check_pictures(steps,methods("editor/selectionmime.h","ClipboardOutput::Selection",
                                 {"publish":4,"formats":0}))
    cursor, document, selected, value, dispatch, *_ = steps
    checked(expr(var(cursor, "c")) == ("this.textCursor",) and
            expr(var(document, "doc")) == ("this.document",) and
            expr(var(selected,"range"))=="c" and expr(var(value, "selection")) == ("this.selectionPlainText", "range"), "clipboard selection")
    condition, early = dispatch["inner"]
    checked(early["kind"] == "ReturnStmt" and expr(early["inner"][0]) ==
            ("sourceMime", "selection.text", "rich"), "literal copy must precede rich export")
    op, a, b = expr(condition)
    checked(op == "copySource", "copy admission")
    names = {"selection.hasSource":"some", "selection.onlySource":"every"}
    return f"""Require Import Kernel Paths EditRender.
Definition nativeClipboard (some every formatted:bool) (text:Text) (other:Mime) :=
  if copySource {names[a]} {names[b]} then
    mime text (if formatted then Some text else None) None None
  else other.
""" + web

def verify_target():
    if __package__:
        from .frames import early, expect, init, returned
    else:
        from frames import early, expect, init, returned
    decl = editor_declaration("clipboardinput.h", "ClipboardInput::Target", "ClassTemplateDecl", "Target")
    record = unique(n for n in decl["inner"] if n.get("completeDefinition"))
    ctor = unique(n for n in record["inner"] if n["kind"] == "CXXConstructorDecl")
    args = {n["anyInit"]["name"]: expr(unique(unique(n["inner"])["inner"]))
            for n in ctor["inner"] if n["kind"] == "CXXCtorInitializer"}
    checked(args == {"editor":"view", "original":("view.document",),
                     "anchor":((("view.textCursor",), "anchor"),),
                     "position":((("view.textCursor",), "position"),),
                     "visible":("view.isVisible",), "unchanged":("!", ("view.isReadOnly",)), "delivery":"drop"},
            "capture both directed endpoints before external reads")
    _, sender, signal, context, callback = unique(ctor["inner"][-1]["inner"])["inner"]
    expect(sender, "this.original")
    expect(signal, ("&", "contentsChange"))
    expect(context, ("&", "this.observer"))
    cond, revoke = unique(callback["inner"][-1]["inner"])["inner"]
    expect(cond, ("||", "removed", "added"))
    expect(revoke, ("=", "this.unchanged", False))
    current = unique(n for n in record["inner"] if n.get("name") == "current")
    valid, cursor, commit = current["inner"][-1]["inner"]
    checked(early(valid,False)==("||", ("!", "this.editor"), ("!", ("this.original.operator bool",))),
            "owner and document must outlive the command")
    expect(init(cursor,"cursor"), ("this.editor.textCursor",))
    returned(commit, ("clipboardTarget", ("==", "this.original", ("this.editor.document",)),
                      "this.unchanged", ("!", ("this.editor.isReadOnly",)),
                      ("==", "this.visible", ("this.editor.isVisible",)),
                      ("==", "this.anchor", ("cursor.anchor",)), ("==", "this.position", ("cursor.position",))))


def verify_entries(body, raw):
    if __package__:
        from .frames import early, expect, init, returned
    else:
        from frames import early, expect, init, returned
    for method in (body["pasteMime"],raw["insertSource"]):
        target, prepared, guard = method[:3]
        checked(list(map(expr,init(target,"target")["inner"]))==["this","drop"],"drop and paste share the current target")
        expect(init(prepared,"prepared"),("defaultValue","QMimeData"))
        checked(early(guard,None)==("!",("preparePaste","this","mime","prepared","target")),
                "preparation must finish before any mutation")
    snapshot, destination, _, call = body["pasteMime"][3:]
    expect(snapshot, ("=","mime",("&","prepared")))
    expect(init(destination,"destination"),("this.textCursor",))
    expect(call, ("this.insertClipboard","target","mime","mode","origin"))
    gate, committing, capture, intent, replacement, branch, edit, _, begin, insert, _, _, _, end, _, _ = body["commitPaste"]
    checked(early(gate,None)==("!",("grant.current",)), "body grant")
    expect(committing,("grant.committing",))
    expect(init(capture,"destination"),("this.textCursor",))
    expect(init(intent,"intent"), ("this.inputRange.bind","destination",("||",("!","this.automaticReading"),"annotated")))
    expect(init(replacement,"replacement"), ("this.history.expectReplacement","destination"))
    expect(branch["inner"][0],("||",("||",("!","this.automaticReading"),"annotated"),
                               ("this.literalTarget","destination")))
    returned(branch["inner"][1],("operator()","insert"))
    expect(init(edit,"edit"), "destination")
    expect(begin,("edit.beginEditBlock",))
    expect(insert, ("operator()","insert"))
    expect(end, ("edit.endEditBlock",))
    check = body["preparePastedImages"][-3]["inner"][-1]["inner"]
    expect(check[-2], ("loop.exec","ExcludeUserInputEvents"))
    checked(early(check[-1],False)==("||",("!",("self.operator bool",)),("!",("target.current",))),
            "remote image completion must reacquire its original destination")
    plain, supplied, code, htmlPlain, md, gate, empty, convert, fallback, guard, committing, receipt, put = raw["insertSource"][3:]
    expect(init(plain,"plain"),("prepared.text",))
    expect(init(supplied,"supplied"), ("markdown",("&","prepared")))
    expect(init(md,"markdown"),("if",("||","literal",("!","preferMarkdown")),"supplied",
           ("formatted",("&","prepared"),"supplied")))
    expect(init(code,"literal"), ("this.literalTarget",("this.textCursor",)))
    expect(htmlPlain["inner"][0],("&&",("&&",("&&",("||","literal",("!","preferMarkdown")),
           ("plain.isEmpty",)),("supplied.isEmpty",)),("prepared.hasHtml",)))
    expect(htmlPlain["inner"][1],("operator=","plain",((("clipboardText",("prepared.html",)),"remove"),
           "ObjectReplacementCharacter","default")))
    checked(early(gate,None)==("!",("target.current",)), "target before conversion")
    expect(init(empty,"text"), ("defaultValue","QString"))
    test, apply = convert["inner"]
    available, condition = strip(test)["inner"]
    expect(available, ("this.clipboardMarkdown.operator bool",))
    *decision, flavor = strip(condition)["inner"]
    inputs=("preferMarkdown","literal",("!",("plain.isEmpty",)),("!",("markdown.isEmpty",)))
    checked(tuple(map(expr,decision)) == ("importContent",*inputs), "conversion policy")
    expect(strip(flavor)["inner"][0],"prepared.hasFormat")
    checked(unique(n for n in walk(flavor) if n.get("kind")=="StringLiteral")["value"] ==
            '"application/x-guidance-rich"', "native clipboard flavor")
    callback, invoke = apply["inner"]
    expect(init(callback,"convert"), "this.clipboardMarkdown")
    expect(invoke, ("operator=","text",("operator()","convert","target",("&","prepared"))))
    blank, assign = fallback["inner"]
    expect(blank,("text.isEmpty",))
    expect(assign, ("operator=","text",("if",("preferSource",*inputs),"markdown","plain")))
    checked(early(guard,None)==("||",("!",("target.current",)),("!",("hasContent",("text.size",)))),
            "final source gate")
    expect(committing,("target.committing",))
    expect(init(receipt,"intent"),("this.inputRange.bind",("this.textCursor",),"default"))
    expect(put, ("this.insertPlainText",("normalized","text")))
    for f in (raw["cutSource"],body["cut"]):
        checked(early(f[3 if f is raw["cutSource"] else 4],None)==("!",("target.current",)),
                "cut must recheck the target after clipboard delivery")


def verify_input():
    if __package__:
        from .frames import methods
        from .ime import wiring
    else:
        from frames import methods
        from ime import wiring
    verify_target()
    body = methods("editor/writingpage.h","WritingPage",
                   {"insertClipboard":4,"htmlVisibleText":2,"pasteMime":4,"cut":0,"preparePastedImages":4,"commitPaste":3,"inputMethodEvent":1})
    raw = methods("editor/markdownsourceedit.h","MarkdownSourceEdit",
                  {"insertSource":3,"cutSource":0,"inputMethodEvent":1})
    verify_entries(body,raw)
    wiring(body["inputMethodEvent"],raw["inputMethodEvent"])
    return web_choice(body)


def web_choice(body):
    """Lower the web vs text choices after literal, private and image dispatch."""
    if __package__:
        from .frames import expect, init, early
        from .viewport import lower
    else:
        from frames import expect, init, early
        from viewport import lower
    reader=body["htmlVisibleText"]
    expect(reader[4],("readHtml","parsed","html"))
    pointer,store=reader[5]["inner"]
    expect(pointer,"grid")
    expect(store,
           ("=",("*","grid"),("!",((("tables",("&","parsed")),"isEmpty"),))))
    s=body["insertClipboard"]
    checked(early(s[0],None)==("!",("grant.current",)), "before MIME reads")
    expect(init(s[16],"webGrid"),False)
    expect(init(s[17],"webCode"),("present","html"))
    expect(init(s[5],"markdown"),("if",("==","mode","Plain"),"supplied",("formatted","mime","supplied")))
    leaves={"webCode":"code",((("this.htmlVisibleText","html",("&","webGrid")),"isEmpty"),):"emptyView",
            "webGrid":"grid",("math.hasSources",):"carrier",("this.htmlHasStructuredContent","html"):"otherStructure",
            "imageOnly":"onlyImage","markdownDefault":"defaultMD","structured":"complex",
            ("plain.isEmpty",):"plainEmpty",("html.isEmpty",):"htmlEmpty",
            ("==","mode","Markdown"):"md",("==","mode","Rich"):"rich",
            "formulaSource":"formula","htmlFallback":"fallback","htmlImage":"image",
            ("this.looksLikeMarkdown","plain"):"looks"}
    image=lower(expr(init(s[18],"imageOnly")),leaves)
    structure=lower(expr(init(s[20],"structured")),leaves)
    text=lower(expr(s[27]["inner"][0]),leaves)
    expect(init(s[28],"htmlFallback"),("externalMarkup",("==","mode","Markdown"),
                                       ("plain.isEmpty",),"imageOnly","structured"))
    gate,branch=s[29]["inner"]
    markup=lower(expr(gate),leaves)
    inline=lower(expr(branch["inner"][0]["inner"][0]),leaves)
    return f"""Require Import PasteProgram.
Inductive WebChoice := WebText | WebFragment | WebContinue.
Definition webChoice (md rich defaultMD plainEmpty htmlEmpty emptyView grid
                      otherStructure image formula looks carrier code:bool) :=
 let onlyImage:={image} in
 let complex:={structure} in
 if {text} then WebText else
 let fallback:=externalMarkup md plainEmpty onlyImage complex in
 if {markup} then (if {inline} then WebText else WebFragment)
 else WebContinue.
"""
