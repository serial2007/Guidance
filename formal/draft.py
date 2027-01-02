"""Read the formula draft's cursor transport and verify the two commit gates.

Positions here are editable units after normalizing the native sentinel.
The glyph produced by TeX, whitespace trimming and Markdown serialization
are separate from the transport and submission of the untrimmed payload.
"""
if __package__:
    from .frames import methods, expect, init, returned, early, arrow
    from .viewport import checked, expr, strip, unique
else:
    from frames import methods, expect, init, returned, early, arrow
    from viewport import checked, expr, strip, unique


def move(m):
    left, right, gone = m["follow"]
    test, shifted = left["inner"]
    expect(test, ("earlier", "this.first", "this.limit", "pos", ("+", "pos", "removed")))
    new, = shifted["inner"]
    kind, name, values = expr(new)
    checked(shifted["kind"] == "ReturnStmt" and (kind, name, values[0]) ==
            ("construct", "Interval", "fields"), "expected a single shifted target")
    test, same = right["inner"]
    expect(test, ("later", "this.first", "this.limit", "pos"))
    returned(same, ("*", "this"))
    returned(gone, ("defaultValue", "std::optional<Interval>"))

    def arithmetic(x):
        if isinstance(x, str):
            return {"this.first":"first t", "this.limit":"limit t",
                    "removed":"removed", "added":"added"}[x]
        op, a, b = x
        checked(op in ("+", "-"), x)
        return f"({arithmetic(a)}{op}{arithmetic(b)})"

    start, finish = map(arithmetic, values[1:])
    return f"""Require Import DraftProgram.
Record Interval := interval {{ first:nat; limit:nat }}.
Definition follow (t:Interval) (pos removed added:nat) : option Interval :=
  if earlier (first t) (limit t) pos (pos+removed)
  then Some (interval {start} {finish})
  else if later (first t) (limit t) pos then Some t else None.
"""


def submission(m):
    c, line, pair, tail, end, i, loop, gate, depth, quoted, blocks, nested, submit = m["closeDelimiter"]
    expect(init(c, "c"), ("this.inputCursor",))
    expect(init(line, "line"), ((("c.block",), "text"),))
    expect(init(pair, "paired"), ("operator()", "this.display"))
    expect(init(tail, "tail"), ("line.endsWith", "36", "default"))
    expect(init(end, "end"), ("-", ("line.size",), ("construct", "int", ("&&", "paired", "tail"))))
    expect(init(i, "i"), "end")
    test, step = loop["inner"]
    checked(loop["kind"] == "WhileStmt", "slash scan")
    expect(test, ("&&", (">", "i", "0"), ("operator==", ("operator[]", "line", ("-", "i", "1")), "92")))
    expect(step, ("--", "i"))
    checked(early(gate, False) == ("!", ("closeDraft", ("operator==","this.typedOpener","paired"), ("this.isReadOnly",), ("c.hasSelection",),
            ("c.atEnd",), "paired", "tail", ("%", ("-", "end", "i"), "2"))), "closing eligibility")
    expect(init(depth,"depth"),"0")
    expect(init(quoted,"quoted"),False)
    start,_,valid,next_,body=blocks["inner"]
    expect(init(start,"block"),((("this.document",),"begin"),))
    expect(valid,("block.isValid",))
    expect(next_,("operator=","block",("block.next",)))
    units,reset,each=body["inner"]
    expect(init(units,"units"),("block.text",))
    expect(reset,("=","quoted",False))
    expect(each["inner"][1]["inner"][0]["inner"][-1],"units")
    chain,=each["inner"][-1]["inner"]
    for cond,action in [("quoted",("=","quoted",False)),(("operator==","ch","92"),("=","quoted",True)),
                        (("operator==","ch","123"),("++","depth"))]:
        test,step,chain=chain["inner"]
        expect(test,cond)
        expect(step,action)
    test,step=chain["inner"]
    expect(test,("&&",("operator==","ch","125"),"depth"))
    expect(step,("--","depth"))
    checked(early(nested,False)=="depth","nested dollar is data")
    returned(submit, ("operator()", "this.finish", True, False, "paired"))


def observe(m):
    target = arrow("this.active", "range")
    doc = arrow("this.active", "document")
    size = arrow("this.active", "size")
    missing = ("||", ("!", ("this.active.operator bool",)), ("!", ((target, "operator bool"),)))
    ignore, read, invalid, follow, update = m["observe"]
    checked(early(ignore, None) == ("||", ("||", missing, ("operator!=", doc, "doc")),
            ("&&", ("!", "removed"), ("!", "added"))), "foreign notification")
    expect(init(read, "size"), ("-", ("doc.characterCount",), "1"))
    test, lose = invalid["inner"]
    expect(test, ("!", ("editableExtent", size, "size", "pos", "removed", "added")))
    reset, stop = lose["inner"]
    expect(reset, ((target, "reset"),))
    returned(stop, None)
    expect(follow, ("operator=", target, (arrow(target, "follow"), "pos", "removed", "added")))
    expect(update, ("=", size, "size"))
    guard, split, cursor, first, second, result = m["target"]
    checked(early(guard, ("defaultValue", "QTextCursor")) == ("||", ("||",
            ("||", missing, ("!", ((doc, "operator bool"),))),
            ("operator!=", doc, ("this.page.document",))),
            ("!=", size, ("-", (arrow(doc, "characterCount"),), "1"))), "draft owner")
    binding, = split["inner"]
    read, a, z = binding["inner"]
    expect(read, ("operator*", target))
    checked((a["name"], z["name"]) == ("a", "z"), "directional endpoints")
    expect(init(cursor, "c"), ((doc, "operator QTextDocument *"),))
    flip = arrow("this.active", "reversed")
    expect(first, ("c.setPosition", ("if", flip, "z", "a"), "default"))
    expect(second, ("c.setPosition", ("if", flip, "a", "z"), "KeepAnchor"))
    returned(result, "c")
    lock, mode, button = m["setLocked"]
    expect(lock, ("this.input.setReadOnly", "locked"))
    expect(mode, ("this.mode.setEnabled", ("!", "locked")))
    expect(button, ("this.done.setEnabled", ("!", "locked")))


def editor(m):
    lock, notify = m["setReadOnly"][6]["inner"]
    expect(lock, "this.formulaPanel")
    expect(notify, ("this.formulaPanel.setLocked", "on"))
    wire = strip(m["wirePageDocument"][7])
    callback = unique(strip(n) for n in wire["inner"] if strip(n)["kind"]=="LambdaExpr")
    gate, notify = callback["inner"][-1]["inner"][8]["inner"]
    expect(gate, ("&&", "this.formulaPanel", ("!", "this.page.history.automatic")))
    expect(notify, ("this.formulaPanel.observe", "doc", "pos", "removed", "added"))
    guard, = m["canInsertFormula"]
    returned(guard, ("allowNew", ("!", ("this.page.isReadOnly",)), ("!", ("this.inSource",)),
                     ("this.formulaPanel.isHidden",), ("protectedBlocks", "c"),
                     ("this.hasInlineCode",), ("c.hasComplexSelection",)))
    body = m["finishFormula"]
    guard,settle=body[1]["inner"]
    expect(guard,("&&","accept",("!",("this.formulaPanel.publishing",))))
    expect(settle,("this.formulaPanel.input.settlePreedit",))
    body=[body[0],*body[2:]]
    expect(init(body[1], "ticket"), ("this.formulaPanel.ticket",))
    checked(early(body[2], False) == ("||", ("!", ("ticket.operator bool",)),
            ("this.formulaPanel.publishing",)), "no recursive publication")
    expect(init(body[5], "create"), ("this.formulaPanel.inserting",))
    exists, read, allowed = init(body[8], "current")["inner"][-1]["inner"]
    checked(early(exists, False) == ("!", ("self.operator bool",)), "window lifetime")
    expect(read, ("operator=", "c", ("this.formulaPanel.target",)))
    same=("sameDraft",("operator==","ticket",("this.formulaPanel.ticket",)),
          ("operator==","draft",("captureUnits",("this.formulaPanel.input.document",),"default")),
          ("==","display",("operator()","this.formulaPanel.input.display")))
    returned(allowed, ("authorized",same,("&&",("!",("c.isNull",)),
            ("||","create",("this.formulaPanel.ownsFormula","c"))), ("!", ("this.formulaPanel.publishing",)),
            ("!", ("this.page.isReadOnly",)), ("!", ("this.inSource",))))
    expired = ("!", ("operator()", "current"))
    expect(body[9]["inner"][0], expired)
    expect(init(body[7], "draft"), ("captureUnits", ("this.formulaPanel.input.document",), "default"))
    checked(early(body[10], False) == ("&&", "paired", ("||", ("!", "display"),
            ("!", ("draft.endsWith", "36", "default")))), "only consume a closing delimiter")
    expect(init(body[11],"src"),("if","paired",("draft.chopped","1"),"draft"))
    expect(init(body[12],"old"),("if","create",("if",("c.hasSelection",),("c.charFormat",),
          ("textInputFormat","this.page")),("selectedFormula","c")))
    expect(init(body[15],"changed"),("submit","accept",((("src.trimmed",),"isEmpty"),),"create",
          ("!=","display","wasDisplay"),("operator!=","src",("old.stringProperty","Source"))))
    prep=body[17]["inner"][1]["inner"]
    expect(prep[6],("operator=","next",("makeFormat","tex","display","size","zoom","doc","default")))
    expect(prep[7],("retainSource","next","src","tex"))
    checked(early(body[18], False) == expired, "authorization after preparing the glyph")
    expect(init(body[19], "publishing"), ("this.formulaPanel.reserve",))
    gate, write = body[20]["inner"]
    expect(gate, "changed")
    steps = write["inner"]
    expect(init(steps[1],"intent"), ("this.page.inputRange.bind","c","default"))
    expect(steps[3], ("c.beginEditBlock",))
    condition,create,change=steps[4]["inner"]
    expect(condition,("||","create",("&&","display",("!","wasDisplay"))))
    remove,plain,layout,lo,image,hi,stop=create["inner"]
    expect(remove["inner"][0],("c.hasSelection",))
    expect(remove["inner"][1],("c.removeSelectedText",))
    expect(layout["inner"][0],"display")
    _,before,after,*_=layout["inner"][1]["inner"]
    expect(before["inner"][0],("!",("c.atBlockStart",)))
    expect(before["inner"][1],("c.insertBlock","plain",("rect",)))
    expect(after["inner"][0],("!",("c.atBlockEnd",)))
    expect(after["inner"][1]["inner"][0],("c.insertBlock","f",("rect",)))
    expect(after["inner"][1]["inner"][1],("c.movePosition","PreviousBlock","default","default"))
    expect(image,("c.insertImage","next"))
    expect(stop["inner"][0],("&&","display",("!",((((("c.block",),"next"),),"isValid"),))))
    expect(stop["inner"][1]["inner"][0],("c.insertBlock","plain",("proseFont","input",("c.block",))))
    expect(change["inner"][0],("c.setCharFormat","next"))
    expect(steps[-4], ("c.endEditBlock",))
    expect(body[22], ("this.formulaPanel.dismiss", "c"))


def extract_draft():
    source = "editor/formulapanel.h"
    submission(methods(source, "FormulaSourceEdit", {"closeDelimiter":0}))
    m=methods(source,"FormulaPanel",dict(observe=4,target=0,setLocked=1,open=7,selectedFormula=1,ownsFormula=1))
    observe(m)
    expect(m["open"][0],("operator=","this.active",("make_shared","cursor","create","display","text")))
    guard,read,ret=m["selectedFormula"]
    count=("-",("c.selectionEnd",),("c.selectionStart",))
    char=((("c.document",),"characterAt"),("c.selectionStart",))
    checked(early(guard,("defaultValue","QTextCharFormat"))==("||",("||",("c.isNull",),("!=",count,"1")),
          ("operator!=",char,"ObjectReplacementCharacter")),"one selected object")
    expect(read,("c.setPosition",("c.selectionEnd",),"default"))
    returned(ret,("c.charFormat",))
    gate,format_,ret=m["ownsFormula"]
    checked(early(gate,False)==("||",("||",("!",("this.active.operator bool",)),("c.isNull",)),
        ("operator!=",("c.document",),arrow("this.active","document"))),"same document")
    expect(init(format_,"f"),("selectedFormula","c"))
    returned(ret,("sameObject",count,("operator==",char,"ObjectReplacementCharacter"),("isFormula","f"),
        ("operator==",("f.stringProperty","Source"),arrow("this.active","originalSource")),
        ("==",("f.boolProperty","Display"),arrow("this.active","originalMode"))))
    if __package__:
        from .viewport import editor_declaration
    else:
        from viewport import editor_declaration
    keep=editor_declaration("../document/formula.h","Formula::retainSource","FunctionDecl","retainSource",
                           definition=True)["inner"][-1]["inner"]
    checked(early(keep[0],None)==("!",("format.isImageFormat",)),"logical object")
    expect(keep[1]["inner"][0],("operator!=","source","tex"))
    expect(keep[1]["inner"][1],("format.setProperty","Expanded","tex"))
    expect(keep[2],("format.setProperty","Source","source"))
    return move(methods("document/draftinterval.h", "DraftKernel::Interval", {"follow":3}))+"""
From Corelib Require Import Lists.ListDef.
Require Import EditRender.
Fixpoint groupDepth (units:Text) (depth:nat) (quoted:bool) :=
 match units with
 | []=>depth
 | c::t=>if quoted then groupDepth t depth false else
   if Nat.eqb c 92 then groupDepth t depth true else
   if Nat.eqb c 123 then groupDepth t (S depth) false else
   if Nat.eqb c 125 then groupDepth t (pred depth) false else groupDepth t depth false end.
Fixpoint draftDepth rows initial :=
 match rows with []=>initial | lineUnits::rest=>draftDepth rest (groupDepth lineUnits initial false) end.
Definition closes rows opener locked selected atEnd paired tail escaped :=
 andb (closeDraft opener locked selected atEnd paired tail escaped)
      (Nat.eqb (draftDepth rows 0) 0).
Definition freshDraft ticket sameText sameMode creation ok count glyph formula source style unlocked writable body :=
 authorized (sameDraft ticket sameText sameMode)
 (andb ok (orb creation (sameObject count glyph formula source style))) unlocked writable body.
Definition objectBody create display was atStart atEnd more :=
 if orb create (andb display (negb was)) then
 (if andb display (negb atStart) then [10] else []) ++ 65532::
 (if andb display (orb (negb atEnd) (negb more)) then [10] else [])
 else [65532].
"""
