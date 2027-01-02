"""Clang binding of the final single-field edit and the cell writer.

The editor grants original coordinates. Fragment boundaries are observations
from the live document. The model preserves all metadata at each retained
unit and checks dispatch to formula, image, ruby and code writers. It does
not interpret Qt's font rasterizer or claim to verify MD4C internals.
"""
if __package__:
    from .frames import methods, init, expect, returned
    from .viewport import checked, expr, strip, unique, walk
else:
    from frames import methods, init, expect, returned
    from viewport import checked, expr, strip, unique, walk


def source(m):
    cell, code, body = m["serializeCellMarkdown"]
    expect(init(cell,"cell"),("table.cellAt","row","column"))
    expect(code["inner"][0],("code",((("cell.firstCursorPosition",),"block"),)))
    returned(body, ("serializeCellSlice","table","cell",("cell.firstPosition",),("cell.lastPosition",),
                    "pure","spelling"))
    gate = unique(stmt for stmt in m["bodyGapSpelling"] if any(
        x.get("referencedDecl",{}).get("name")=="serializeCellSlice" for x in walk(stmt)))
    test, block = gate["inner"]
    expect(test,"singleCell")
    end=("+","after","added")
    expect(init(m["bodyGapSpelling"][9],"current"),("if","cell",("cell.cellAt","after"),("rect",)))
    expect(init(m["bodyGapSpelling"][10],"singleCell"),("&&",("&&",("current.isValid",),
           ("inside","after",end,("current.firstPosition",),("current.lastPosition",))),
           ("!",("this.ownsGrid",("*","cell"),"after",end))))
    value, separate, write=block["inner"]
    expect(init(value,"value"),("serializeCellSlice","cell","current","after",end,
                                  "this.page.pureMarkdown","Entity"))
    expect(separate["inner"][0],("!",("verbatim","first")))
    expect(separate["inner"][1],("operator=","value",("isolateCellMarkup","source","left","right",
                                                       ("move","value"))))
    returned(write,("operator()","splice","left","right","value"))


def selection(m):
    protect,start,stop,whole,_,_,blocks,finish,done=m["serializeCellSlice"]
    expect(init(protect,"protect"),("!=","spelling","Normal"))
    find=(("table.document",),"findBlock")
    expect(init(start,"first"),(find,"from"))
    expect(init(stop,"last"),(find,"stop"))
    expect(init(whole,"whole"),("&&",("==","from",("cell.firstPosition",)),
                                ("==","stop",("cell.lastPosition",))))
    begin,_,valid,advance,b=blocks["inner"]
    expect(init(begin,"block"),"first")
    expect(valid,("block.isValid",))
    expect(advance,("operator=","block",("block.next",)))
    (paragraph, code, repair, _, layout, cursor, _, _, reserve, loop, line, style, _, row,
     fields, _, append, last)=b["inner"]
    expect(paragraph["inner"][0],("operator!=","block","first"))
    checked([t["value"] for t in walk(paragraph) if t["kind"]=="StringLiteral"]==['"&#10;"','"&#x2029;"'],
            "cell paragraph spelling")
    expect(code["inner"][0],("code","block"))
    full,unit,partial=code["inner"][1]["inner"][0]["inner"]
    expect(full,"whole")
    expect(unit,("operator+=","result",("takeCellCode","block","last")))
    expect(partial["inner"][-1],("operator+=","result",("codeCellPayload",
           ((("block.text",),"mid"),"left",("-","right","left")))))
    expect(repair["inner"][0],("sourceLine","block"))
    expect(layout,("copy.setLayoutEnabled",False))
    expect(init(cursor,"out"),("&","copy"))
    expect(reserve["inner"][0],"protect")
    seed,raw,attrs,result=reserve["inner"][1]["inner"]
    expect(init(seed,"reserve"),"Cell")
    expect(raw,("reserve.observe",("block.text",)))
    expect(result,("operator=","marker",("reserve.token",)))
    begin,_,valid,advance,body=loop["inner"]
    expect(init(begin,"it"),("block.begin",))
    expect(valid,("!",("it.atEnd",)))
    expect(advance,("operator++","it"))
    fragment,left,right,empty,fmt,value,guard,put=body["inner"]
    expect(init(fragment,"frag"),("it.fragment",))
    base=("frag.position",)
    expect(init(left,"left"),("qMax","from",base))
    expect(init(right,"right"),("qMin","stop",("+",base,("frag.length",))))
    expect(empty["inner"][0],(">=","left","right"))
    checked(empty["inner"][1]["kind"]=="ContinueStmt","discard empty intersection")
    expect(init(fmt,"format"),("frag.charFormat",))
    expect(init(value,"value"),((("frag.text",),"mid"),("-","left",base),("-","right","left")))
    expect(guard["inner"][0],("&&",("&&","protect",("!",("special","format"))),
                              ("!",("format.hasProperty","Reading"))))
    expect(init(guard["inner"][1]["inner"][0],"safe"),
           ("encodeCellText","cell","left","value",("==","spelling","Entity")))
    expect(put,("out.insertText","value","format"))
    expect(init(line,"line"),("write",("&","copy"),"pure",True))
    call,dest,source,markup,complete=strip(append)["inner"]
    checked(list(map(expr,(call,dest,source,complete)))==["append","result","block","whole"],
            "clip before attaching a list prefix")
    owner,unit,body,_=strip(markup)["inner"]
    expect(owner,"line.replace")
    expect(unit,"10")
    checked([t["value"] for t in walk(body) if t["kind"]=="StringLiteral"]==['u"<br/>"'],
            "line breaks inside one physical row")
    checked(list(map(expr,finish["inner"]))==["whole",("finish","result","first")],
            "protect whole cells once")
    expect(style["inner"][0],("&&",("!","pure"),"whole"))
    expect(init(row,"row"),("operator+",("operator+","124","line"),"124"))
    expect(init(fields,"fields"),("tableCells","row","1"))
    expect(last["inner"][0],("operator==","block","last"))
    checked(last["inner"][1]["kind"]=="BreakStmt","last block of slice")
    returned(done,"result")


def writers(m):
    frag,fmt,_,branch=m["render"][3]["inner"][-1]["inner"]
    expect(init(frag,"frag"),("it.fragment",))
    expect(init(fmt,"f"),("frag.charFormat",))
    has,reading,rest=branch["inner"]
    expect(has,("f.hasProperty","Reading"))
    expect(init(reading["inner"][0],"ruby"),("markup","it","this.heading","this.pure",("&","style")))
    expect(reading["inner"][2],("this.markup","ruby","style"))
    test,objects,other=rest["inner"]
    expect(test,("f.isImageFormat",))
    formula,tex,image=objects["inner"][1]["inner"]
    expect(formula,("isFormula","f"))
    expect(tex["inner"][1],("this.markup",((("formulaText","f","b","this.cell"),"repeated"),
                                          ("frag.length",)),"style"))
    expect(image["inner"][0],("this.markup",((("imageMarkup","f","this.pure","this.cell"),"repeated"),
                                             ("frag.length",)),"default"))
    expect(other["inner"][0],("f.fontFixedPitch",))
    code=other["inner"][1]["inner"]
    expect(init(code[2],"marks"),("this.emphasis","f"))
    stop=code[-2]["inner"][-1]["inner"][2]["inner"]
    checked(stop[1]["kind"]=="BreakStmt" and
            expr(stop[0])[1][1][1][1][2]==("!=",("this.emphasis","other"),"marks") and
            expr(stop[0])[1][1][1][2]==("!=",("linked","other"),"this.inLink"),
            "adjacent runs with different emphasis must be separate")
    guard,alone = code[-1]["inner"]
    expect(guard,("!",("this.joinCode","frag","text","style","marks","b","next")))
    expect(alone,("this.markup",("wrapEmphasis",("write","text","this.cell","this.inLink"),("&","marks","Bold"),
                    ("&","marks","Italic"),("&","marks","Strike")),"style"))


def extract_cell_spelling():
    m=methods("editor/editor.h","Editor",{"serializeCellMarkdown":5,"serializeCellSlice":6,"bodyGapSpelling":3})
    source(m)
    selection(m)
    writers(methods("document/markdownwriter.cpp","Markdown::(anonymous namespace)::InlineWriter",{"render":2}))
    return program


program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender ScopeProgram.
(* meta carries the original format, including its complete object
   properties. No branch constructs a replacement text format. *)
Record Meta := meta { reading:bool; image:bool; formula:bool; mono:bool; properties:Text }.
Inductive Channel := Ruby | TeX | Picture | CodeSpan | Prose.
Definition dispatch f :=
  if reading f then Ruby else if image f then
  (if formula f then TeX else Picture) else if mono f then CodeSpan else Prose.
Definition Atom := (Meta*nat)%type.
Definition Fragment := (Meta*Text)%type.
Definition tag (f:Meta) (u:nat) := (f,u).
Definition clip (a z p:nat) (x:Fragment) : list Atom :=
  let left:=Nat.max a p in
  let right:=Nat.min z (p+length (snd x)) in
  if Nat.ltb left right then
    map (tag (fst x)) (firstn (right-left) (skipn (left-p) (snd x)))
  else [].
Fixpoint emitRange a z p (runs:list Fragment) :=
  match runs with
  | []=>[]
  | x::xs=>clip a z p x++emitRange a z (p+length (snd x)) xs
  end.
Definition narrow a z lo hi p runs :=
  if inside a z lo hi then Some (emitRange a z p runs) else None.
"""
