"""Projection of the mutation steps taken by live automatic formatting.

Ranks and operands come from the cursor calls. Pattern recognition and the
effect of a font/style on Qt glyphs are independent of these text cuts.
"""
if __package__:
    from .viewport import editor_declaration, walk, unique, strip, expr, checked
    from .frames import expect, init, returned, early, arrow, methods
else:
    from viewport import editor_declaration, walk, unique, strip, expr, checked
    from frames import expect, init, returned, early, arrow, methods


def escape_pair(m):
    body=m["buildMarkdownCursorMap"]
    expect(init(body[4],"literalRows"),("mapped","md","formulas"))
    expect(init(body[5],"mathIndex"),"0")
    skip,match=body[-2]["inner"][-1]["inner"][5:7]
    item=("formulas.at","mathIndex")
    for node,op in ((skip,"<"),(match,"==")):
        expect(node["inner"][0],("&&",("<","mathIndex",("formulas.size",)),(op,(item,"first"),"i")))
    expect(skip["inner"][1],("++","mathIndex"))
    past,add,advance,jump,resume=match["inner"][1]["inner"]
    expect(init(past,"past"),(item,"end"))
    expect(add,("out.appendObject","i","past"))
    expect(advance,("++","mathIndex"))
    expect(jump,("=","i","past"))
    checked(skip["kind"]=="WhileStmt" and match["kind"]=="IfStmt" and
            resume["kind"]=="ContinueStmt","consume full formula once")
    # The writer's contextual choice is the arbitrary boolean in spell.
    # Read both the protected branch and its unconditional output glyph.
    writer = editor_declaration("../document/markdownwriter.cpp",
                                "Markdown::(anonymous namespace)::literal", "FunctionDecl", "literal")
    body = unique(n for n in writer["inner"] if n["kind"]=="CompoundStmt")
    loop = unique(n for n in body["inner"] if n["kind"]=="ForStmt")
    escape, append = loop["inner"][-1]["inner"][-2:]
    decide, slash = escape["inner"]
    expect(decide, ("||", ("operator==","ch","92"),
                    ("&&","protect",("punctuation",("ch.unicode",)))))
    expect(slash, ("operator+=","out","92"))
    expect(append, ("operator+=","out","ch"))
    # A slash and one punctuation unit have one cursor-map output. Once
    # accepted, control must not fall through to the delimiter scanner.
    branch = unique(n for s in m["buildMarkdownCursorMap"] for n in walk(s)
                    if n.get("kind") == "IfStmt" and any(v.get("referencedDecl", {}).get("name")
                    == "punctuation" for v in walk(n["inner"][0])))
    test, process = branch["inner"]
    next_index = ("+", "i", "1")
    token = ("operator[]", "md", next_index)
    expect(test, ("&&", ("&&", ("operator==", "ch", "92"), ("<", next_index, "n")),
                  ("punctuation", ((token, "unicode"),))))
    token_span, add, bump, resume = process["inner"]
    expect(token_span, ("out.compounds.append",("fields",next_index,"i",next_index)))
    expect(add, ("operator()", "add", token, next_index))
    expect(bump, ("+=", "i", "2"))
    checked(resume["kind"] == "ContinueStmt", "quoted punctuation reached a second parser")


def token(n):
    """Decode only the ASCII constants used by the staged key recognizer."""
    n = strip(n)
    if n["kind"] == "StringLiteral":
        return ("string", n["value"])
    if n["kind"] == "ConditionalOperator":
        return ("if", *map(token, n["inner"]))
    if n["kind"] == "UnaryOperator":
        return (n["opcode"],token(n["inner"][0]))
    if n["kind"] == "BinaryOperator":
        return (n["opcode"],*map(token,n["inner"]))
    if n["kind"] in ("CXXOperatorCallExpr","CXXMemberCallExpr"):
        return tuple(map(token, n["inner"]))
    return expr(n)


def pending(m):
    column, owner, attach, spent, result = m["matches"]
    group = lambda name: (((((name+".blockFormat",), "property"), "FenceOwner"), "toULongLong"), "default")
    checked(early(owner,False)==("!=","this.group",group("cursor")), "pending group")
    expect(init(column,"column"), ("cursor.positionInBlock",))
    expect(init(attach,"attached"),("&&",("this.document.operator bool",),
                                  ("operator==","this.document",("cursor.document",))))
    checked(early(spent,("&&",("&&",("&&","tick","attached"),("!",("cursor.hasSelection",))),
           ("==",("cursor.position",),"this.end")))==("!","this.width"),"finished command")
    returned(result, ("consecutive",("cursor.position",),"this.end","this.width","column","attached",
             ("!",("cursor.hasSelection",)),("&&",("&&","attached",(">","this.end","0")),
             ("operator==",(arrow("this.document","characterAt"),("-","this.end","1")),
              ("if","this.money","36","96")))))
    body = m["typeDelimiter"]
    source, cancel = body[0]["inner"]
    expect(source, ("||", ("this.page.textOnly",), ("this.editingFormula",)))
    clear, skip = cancel["inner"]
    expect(clear, ("this.delimiter.reset",))
    returned(skip, False)
    test, reject = body[1]["inner"]
    ptr = "this.delimiter"
    live=(ptr+".operator bool",)
    checked(token(test)==("&&",live,("!",(arrow(ptr,"matches"),("this.page.textCursor",),
            ("operator==","text",("string",'u"`"'))))),"one continuing tick")
    expect(reject, ("this.delimiter.reset",))
    expect(init(body[10],"column"),("c.positionInBlock",))
    expect(init(body[11],"pending"),("if",live,arrow(ptr,"width"),"0"))
    expect(init(body[12],"money"),("&&",live,arrow(ptr,"money")))
    expect(init(body[13],"spent"),("&&",live,("!","pending")))
    saved=expr(init(body[14],"original"))
    checked(saved[:3]==("if",live,("move",arrow(ptr,"history"))),"same marker and history")
    expect(body[15], ("this.delimiter.reset",))
    start, erase, move, restore = init(body[16],"consume")["inner"][-1]["inner"]
    expect(start, ("c.setPosition", ("-", ("c.position",), "pending"), "KeepAnchor"))
    def via_input(node, text, projection):
        method, target, value, render = strip(node)["inner"]
        expect(method, "this.page.history.applyText")
        expect(target,"c")
        expect(value,text)
        callback = unique(x for x in walk(render) if x["kind"]=="LambdaExpr")
        paint, = callback["inner"][-1]["inner"]
        expect(paint,projection)
    via_input(erase, ("defaultValue","const QString"), ("c.removeSelectedText",))
    expect(move, ("this.page.setTextCursor","c"))
    expect(restore, ("this.page.history.resumeInput","this.page",("move","original")))
    expect(init(body[9],"input"), ("this.page.inputFormat",))
    checked(token(init(body[17],"tick"))==("operator==","text",("string",'"`"')) and
            token(init(body[18],"dollar"))==("operator==","text",("string",'"$"')), "typed units")
    expect(body[19]["inner"][0], ("&&", ("input.fontFixedPitch",), ("!", "block")))
    name, block, cell, end, final = strip(init(body[20],"edge"))["inner"]
    expect(name, "fenceAtCaret")
    expect(block, "block")
    checked(strip(cell).get("opcode")=="!=" and strip(cell["inner"][1])["kind"]=="CXXNullPtrLiteralExpr",
            "table boundary")
    expect(cell["inner"][0], ("c.currentTable",))
    expect(end, ("c.atBlockEnd",))
    expect(final, ("||",("!","block"),("!",("sameCodeBlock", ("c.block",), ((("c.block",),"next"),)))))
    expect(init(body[22],"stage"), ("if","money","Money",("if",("==","pending","1"),"Single",
            ("if",(">=","pending","2"),"Double","Idle"))))
    expect(init(body[23],"key"), ("if","tick","Backtick",("if","dollar","Dollar","TextKey")))
    expect(init(body[24],"opening"), ("if","block",("this.bodyOwners.opening",("c.block",)),"0"))
    checked(early(body[25],False)==("&&","block",("<","opening","3")), "only positive tick openers")
    expect(init(body[26],"slash"),"column")
    scan, step = body[27]["inner"]
    char = ((("c.document",),"characterAt"),("-",("+",((("c.block",),"position"),),"slash"),"1"))
    expect(scan, ("&&", ("&&","slash",("operator==", char,"92")),
                  ("||","block",("!",("literalMarkup",("c.block",),("-","slash","1"))))))
    expect(step, ("--","slash"))
    expect(init(body[28],"requested"), ("decide","stage","key","block","edge",
           ("&&",("!","block"),("special","input")), ("%",("-","column","slash"),"2"),
           ("&&",("==","stage","Money"),("this.canInsertFormula","c"))))
    mark=("construct","RawCode::FenceBoundary",("fields",("+","pending","1"),True))
    expect(init(body[29],"action"), ("authorize","requested","block",
           ("&&",("&&","block",("==","requested","Fence")),((mark,"closes"),"opening"))))
    for n, action in enumerate(("Literal","Inline","Math","Fence"), 30):
        expect(body[n]["inner"][0], ("==","action",action))
    returned(body[30]["inner"][1],False)
    inline = body[31]["inner"][1]["inner"]
    expect(inline[1], ("operator()","consume"))
    expect(inline[6], ("c.insertText","text","format"))
    returned(inline[-1], True)
    consume, fmt, launch, exit_ = body[32]["inner"][1]["inner"]
    expect(consume, ("operator()","consume"))
    expect(fmt, ("this.page.setCurrentCharFormat","input"))
    call, cursor, create, display, source, select, end, typed = strip(launch)["inner"]
    checked(tuple(map(expr, (call,cursor,create,display,select,end,typed)))==
            ("this.formulaPanel.open","c",True,"dollar",False,True,True), "formula target")
    test, empty, text = strip(source)["inner"]
    expect(test, "dollar")
    expect(text, "text")
    checked([s["value"] for s in walk(empty) if s["kind"]=="StringLiteral"]==['u""'], "display draft")
    returned(exit_, True)
    fence = body[33]["inner"][1]["inner"]
    expect(fence[-5], ("operator()","consume"))
    gate, leave, enter = fence[-4]["inner"]
    expect(gate,"block")
    expect(enter, ("this.blockStyle", True,"default"))
    expect(leave, ("this.exitCode", ("&&", ("c.atBlockStart",),
                  ("sameCodeBlock", ("c.block",), ((("c.block",),"previous"),)))))
    expect(init(fence[-3],"at"),("this.page.textCursor",))
    begin,consume=fence[-2]["inner"]
    expect(begin,("!","block"))
    expect(consume,("operator=",ptr,("construct","PendingDelimiter",("fields",
           ("at.document",),("at.position",),"0",False,saved[3][-1],group("at")))))
    returned(fence[-1], True)
    guard, suspend = body[34]["inner"]
    expect(guard, ("&&",("!","spent"),("==","action","Begin")))
    expect(suspend, ("operator=","original",("this.page.history.suspend",)))
    guard, write = body[35]["inner"]
    expect(guard,("!",("this.page.insertTextWithScriptFonts","text")))
    via_input(write["inner"][0], "text", ("c.insertText","text","input"))
    expect(body[36], ("operator=",ptr,("construct","PendingDelimiter",("fields",
            ("this.page.document",),((("this.page.textCursor",),"position"),),
            ("if","spent","0",("if",("==","action","Extend"),("+","pending","1"),"1")),
            "dollar",("move","original"),group("c")))))
    wiring = m["wirePageDocument"]
    expect(wiring[1], ("this.editedFences.clear",))
    expect(wiring[2], ("this.delimiter.reset",))
    callback = unique(strip(n) for n in strip(wiring[7])["inner"] if strip(n)["kind"]=="LambdaExpr")
    gate, action = callback["inner"][-1]["inner"][3]["inner"]
    expect(gate, ("&&", ("!", "this.page.history.automatic"), ("||", "removed","added")))
    expect(action["inner"][0], ("this.delimiter.reset",))


def code_owners():
    owners = methods("editor/bodyowners.h", "Logical::BodyOwners",
                     {"bind":5, "opening":1, "bindFence":6})
    expect(owners["bind"][4], ("this.pairedMarkers.clear",))
    fmt, group, result = owners["opening"]
    expect(init(fmt,"format"),("block.blockFormat",))
    expect(init(group,"group"),((("format.property","FenceOwner"),"toULongLong"),"default"))
    returned(result,("this.pairedMarkers.value","group",("format.intProperty","NewFence")))
    bind = owners["bindFence"]
    expect(init(bind[4],"group"),(((((("block.blockFormat",),"property"),"FenceOwner"),
                                  "toULongLong"),"default")))
    expect(init(bind[6],"header"),("+",("construct","int",("raw.lastIndexOf","10",("-","x","2"),"default")),"1"))
    expect(init(bind[8],"opening"),("read",("raw.sliced","header",("-",("-","x","1"),"header"))))
    checked(early(bind[9],False)==("!=","opening.marker","marker"), "opener changed")
    expect(init(bind[14],"minimum","qint64"),"3")
    scan = bind[15]["inner"][-1]["inner"]
    expect(init(scan[0],"lf"),("raw.indexOf","10","pos","default"))
    expect(init(scan[1],"end"),("if",("<","lf","0"),("construct","int",("raw.size",)),("construct","int","lf")))
    expect(init(scan[2],"row"),("raw.sliced","pos",("-","end","pos")))
    expect(init(scan[3],"token"),("read","row"))
    test, accept = scan[5]["inner"]
    expect(test, ("token.closes","marker"))
    save,store,done = accept["inner"][-3:]
    expect(save["inner"][0],("&&","group",(">",("qAbs","token.marker"),"3")))
    expect(save["inner"][1],("this.extendedMarkers.insert","group",("fields",
        ("fields",("-","openingEnd",("qAbs","marker")),"openingEnd"),
        ("fields",("-","closingEnd",("qAbs","token.marker")),"closingEnd"),
        ("construct","int","minimum"))))
    expect(scan[6],("=","minimum",("token.enclosingWidth",("<","marker","0"),"minimum")))
    expect(store["inner"][0], "group")
    expect(store["inner"][1], ("this.pairedMarkers.insert","group","opening.marker"))
    returned(done,True)
    expect(scan[-1],("=","pos",("+","end","1")))


def triggers(m):
    escape_pair(m)
    code_owners()
    pending(m)
    # These three paths all delete [block start, point) in one edit block.
    for name, i in (("typeBlockPrefix",15),("typeTask",10),("insertRule",4)):
        intent, start, select, remove = m[name][i:i+4]
        expect(init(intent,"intent"), ("this.page.inputRange.bind", ("paragraphRange","c"),"default"))
        expect(start, ("c.beginEditBlock",))
        expect(select, ("c.movePosition","StartOfBlock","KeepAnchor","default"))
        expect(remove, ("c.removeSelectedText",))
    emphasis = m["typeEmphasis"]
    expect(init(emphasis[5],"width"), ("+",("-","pos","close"),"1"))
    action = emphasis[-2]["inner"][-1]["inner"]
    expect(init(action[8],"start"), ("+",("block.position",),"open"))
    expect(init(action[9],"finish"), ("+",("block.position",),"close"))
    expect(action[13], ("c.insertText", ("construct", "QString","ch"),"outside"))
    expect(init(action[14],"undoPos"), ("c.position",))
    expect(action[15], ("c.beginEditBlock",))
    cuts = []
    for n in (16,18,19,21):
        op, pos, mode = expr(action[n])
        checked(op == "c.setPosition" and mode == ("default" if n==18 else "KeepAnchor"),
                "emphasis selection direction")
        cuts.append({"start": "start", "finish": "finish",
                     ("+","start","width"): "start+width",
                     ("-","finish","width"): "finish-width"}[pos])
    for n in (17,20):
        expect(action[n], ("c.removeSelectedText",))
    expect(action[28], ("c.endEditBlock",))
    expect(action[29], ("this.page.history.setUndoMarkup", "start","undoPos","width"))
    close, past, first, edge = cuts
    return f"""Definition removePrefix (s:Text) start point := splice s start (point-start) [].
Definition emphasize (s:Text) start finish width point ch :=
  let typed:=splice s point 0 [ch] in
  let trimmed:=splice typed ({close}) (S point-({close})) [] in
  let body:=splice trimmed ({first}) (({past})-({first})) [] in
  (typed,body,({first}),({edge}))."""
