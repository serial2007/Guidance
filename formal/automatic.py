"""Projection of the mutation steps taken by live automatic formatting.

Ranks and operands come from the cursor calls. Pattern recognition and the
effect of a font/style on Qt glyphs are independent of these text cuts.
"""
if __package__:
    from .viewport import editor_declaration, walk, unique, strip, expr, checked
    from .frames import expect, init, returned, early, arrow
else:
    from viewport import editor_declaration, walk, unique, strip, expr, checked
    from frames import expect, init, returned, early, arrow


def escape_pair(m):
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


def pending(m):
    column, result = m["matches"]
    expect(init(column,"column"), ("cursor.positionInBlock",))
    text = ((("cursor.block",), "text"),)
    returned(result, ("consecutive", ("cursor.position",), "this.end", ("this.text.size",), "column",
                      ("&&", ("this.document.operator bool",), ("operator==", "this.document", ("cursor.document",))),
                      ("!", ("cursor.hasSelection",)), ((((text,"left"), "column"), "endsWith"),
                      "this.text", "default")))
    body = m["typeDelimiter"]
    source, cancel = body[0]["inner"]
    expect(source, ("this.page.textOnly",))
    clear, skip = cancel["inner"]
    expect(clear, ("this.delimiter.reset",))
    returned(skip, False)
    test, reject = body[1]["inner"]
    ptr = "this.delimiter"
    expect(test, ("&&", (ptr+".operator bool",),
                  ("!", (arrow(ptr,"matches"), ("this.page.textCursor",)))))
    expect(reject, ("this.delimiter.reset",))
    for i, var, field in ((11,"pending","text"),(12,"original","history")):
        cond = expr(init(body[i],var))
        checked(cond[:3] == ("if", (ptr+".operator bool",), ("move", arrow(ptr,field))),
                "marker and history must come from the same token")
    expect(body[13], ("this.delimiter.reset",))
    start, erase, move, restore = init(body[14],"consume")["inner"][-1]["inner"]
    expect(start, ("c.setPosition", ("-", ("c.position",), ("pending.size",)), "KeepAnchor"))
    expect(erase, ("c.removeSelectedText",))
    expect(move, ("this.page.setTextCursor","c"))
    expect(restore, ("this.page.history.resumeInput","this.page",("move","original")))
    name, block, cell, end, final = strip(init(body[18],"edge"))["inner"]
    expect(name, "fenceAtCaret")
    expect(block, "block")
    checked(strip(cell).get("opcode")=="!=" and strip(cell["inner"][1])["kind"]=="CXXNullPtrLiteralExpr",
            "table boundary")
    expect(cell["inner"][0], ("c.currentTable",))
    expect(end, ("c.atBlockEnd",))
    expect(final, ("||",("!","block"),("!",("sameCodeBlock", ("c.block",), ((("c.block",),"next"),)))))
    fence = body[26]["inner"][1]["inner"]
    checked(early(fence[0], False)==("!","edge"), "do not jump past surviving text")
    expect(fence[-3], ("operator()","consume"))
    gate, leave, enter = fence[-2]["inner"]
    expect(gate,"block")
    expect(enter, ("this.blockStyle", True,"default"))
    expect(leave, ("this.exitCode", ("&&", ("c.atBlockStart",),
                  ("sameCodeBlock", ("c.block",), ((("c.block",),"previous"),)))))
    wiring = m["wirePageDocument"]
    expect(wiring[1], ("this.delimiter.reset",))
    callback = unique(strip(n) for n in strip(wiring[5])["inner"] if strip(n)["kind"]=="LambdaExpr")
    gate, action = callback["inner"][-1]["inner"][3]["inner"]
    expect(gate, ("&&", ("!", "this.page.history.automatic"), ("||", "removed","added")))
    expect(action["inner"][0], ("this.delimiter.reset",))


def triggers(m):
    escape_pair(m)
    pending(m)
    # These three paths all delete [block start, point) in one edit block.
    for name, i in (("typeBlockPrefix",13),("typeTask",8),("insertRule",4)):
        start, select, remove = m[name][i:i+3]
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
