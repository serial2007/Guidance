"""Verify the concrete CSS scanner and the ownership of repair markers.
Only the parser input receives the private marker. Qt values are sequences
of logical UTF-16 units. The first occurrence of */ terminates a comment.
"""
if __package__:
    from .viewport import editor_declaration, checked, expr, unique, walk
    from .fastpath import check_damage
    from .frames import methods, expect, init, returned, early
else:
    from viewport import editor_declaration, checked, expr, unique, walk
    from fastpath import check_damage
    from frames import methods, expect, init, returned, early


def css_program(b):
    # CssCursor is shared between attribute validation, field splitting
    # and the search for an actual stylesheet delimiter.
    start,loop,answer=b
    expect(init(start,"cursor"),("defaultValue","CssCursor"))
    begin,_,cond,step,body=loop["inner"]
    expect(init(begin,"i"),"0")
    expect(cond,("<","i",("value.size",)))
    expect(step,("++","i"))
    char,record,advance=body["inner"]
    expect(init(char,"c"),("operator[]","value","i"))
    expect(record["inner"][0],("&&",("&&","cuts",("cursor.closed",)),("operator==","c","separator")))
    expect(record["inner"][1],("cuts.append","i"))
    expect(advance,("cursor.advance","c"))
    returned(answer,("cursor.closed",))
    check_cursor(methods("document/cssbalance.h","Markdown::CssCursor",
                         {"advance":1,"closed":0,"eligible":0}))
    return """From Corelib Require Import Lists.ListDef.
Require Import EditRender ScopeProgram.
Inductive CssState :=
  | Plain (closers:Text) (quote:nat)
  | Escape (closers:Text) (quote:nat)
  | Slash (closers:Text)
  | Comment (closers:Text) (star:bool)
  | Failed.
Definition cssNormal (stack:Text) (quote c:nat) :=
  if Nat.eqb c 92 then Escape stack quote else
  if negb (Nat.eqb quote 0) then
    if Nat.eqb quote c then Plain stack 0 else
    if Nat.eqb c LF then Failed else Plain stack quote
  else if quoted c then Plain stack c else
  if Nat.eqb c 47 then Slash stack else
  if negb (Nat.eqb (cssCloser c) 0) then Plain (cssCloser c::stack) 0 else
  if cssEnd c then match stack with
    | []=>Failed
    | d::ds=>if Nat.eqb d c then Plain ds 0 else Failed
    end
  else Plain stack 0.
Definition cssNext state c :=
  match state with
  | Plain stack q=>cssNormal stack q c
  | Escape stack q=>Plain stack q
  | Slash stack=>if Nat.eqb c 42 then Comment stack false else cssNormal stack 0 c
  | Comment stack star=>if andb star (Nat.eqb c 47) then Plain stack 0
                         else Comment stack (Nat.eqb c 42)
  | Failed=>Failed
  end.
Fixpoint cssRun st (input:Text) :=
  match input with []=>st | c::rest=>cssRun (cssNext st c) rest end.
Definition closed st :=
  match st with Plain [] 0 | Slash []=>true | _=>false end.
Definition closedCss text := closed (cssRun (Plain [] 0) text).
(* A pending slash is ordinary data before either separator. *)
Definition fieldBoundary st separator c := andb (closed st) (Nat.eqb c separator).
"""

def check_coordinates(m):
    # Structural table indexing and the E-only publication path. No zip by
    # content: position, header separator and field are separate operations.
    owner=m["cell"]
    expect(init(owner[5],"row"),("+",("+","grid.first",("cell.row",)),
                                 ("construct","int",(">",("cell.row",),"0"))))
    expect(init(owner[6],"at"),("this.index.starts.at","row"))
    expect(init(owner[7],"line"),("source.mid","at",("-",("-",("this.index.starts.at",("+","row","1")),"1"),"at")))
    expect(init(owner[8],"cells"),("tableCells","line","grid.columns"))
    expect(owner[-3],("trimCellPadding","line","left","right"))
    returned(owner[-1],("construct","Slice",("fields",("+","at","left"),("+","at","right"))))
    write=m["writeCellRange"]
    expect(init(write[1],"line"),("this.bodyOwners.cellParagraph","this.markdown","base","grid","cell","g.before"))
    expect(init(write[3],"owner"),(("operator->","line"),"raw"))
    body=(("operator->","line"),"body")
    checked([(n["name"],expr(n["inner"][0])) for n in write[4]["inner"]]==
            [("begin",(body,"first")),("end",(body,"last"))],"original paragraph, not entire cell")
    expect(write[5]["inner"][0],(">",("+","g.before","g.removed"),"end"))
    expect(init(write[6],"old"),((("construct","QStringView","this.markdown"),"sliced"),
           "owner.first",("-","owner.last","owner.first")))
    expect(init(write[7],"original"),((("construct","QStringView","base.text"),"sliced"),
           "begin",("-","end","begin")))
    expect(write[9]["inner"][0],("!",("inside","first","last",("cell.firstPosition",),("cell.lastPosition",))))
    condition, body=write[10]["inner"]
    expect(condition,("sourceLine",((("grid.document",),"findBlock"),"first")))
    verify,local,patch,encode,shrink,dest,done=body["inner"]
    expect(verify["inner"][0],("operator!=",("decode","old"),"original"))
    expect(init(local,"next"),("original.toString",))
    expect(patch,("next.replace",("-","g.before","begin"),"g.removed",
                  ("captureUnits",("grid.document",),"first","g.length")))
    expect(init(encode,"encoded"),("encode","next"))
    expect(init(shrink,"part"),("middle","old","encoded"))
    expect(init(dest,"at"),("+","owner.first",("construct","int","part.before")))
    returned(done,("construct","Written",("fields","g.before","g.removed","g.length","at",
                         ("+","at",("construct","int","part.removed")),
                         ("encoded.mid","part.after","part.added"), *("fieldDefault",)*4,("defaultValue","std::shared_ptr<const Boundary>"))))


def check_rows(m):
    b=m["damaged"]
    check_damage(b)
    check_tags(b)
    span=b[13]["inner"][1]["inner"][0]["inner"][-1]["inner"]
    expect(span[2],("&&",("<","n",("lines.size",)),("<=","n",("+","table.first","table.rows"))))
    owner,columns,broken=span[-1]["inner"]
    row=("operator[]","lines","n")
    expect(owner,("=",(row,"table"),True))
    expect(columns,("=",(row,"columns"),"table.columns"))
    expect(broken["inner"][0],("table.literalRows.contains","n"))
    expect(broken["inner"][1],("=",(row,"broken"),True))
    expect(init(b[9],"lexical"),("shieldBlocks","input","lines"))
    protected=m["shieldBlocks"]
    scan=protected[-2]["inner"][-1]["inner"][-1]["inner"][-1]["inner"]
    probe,prior,loop,dispatch,stop=scan[-5:]
    expect(init(probe,"stop"),("rule.boundary.matchView","input",("-",("rest.data",),
          ("input.constData",)),"default","default"))
    expect(init(prior,"crosses"),False)
    n=("operator[]","lines","n")
    pos=("stop.capturedEnd","default")
    begin,_,more,inc,cross=loop["inner"]
    expect(init(begin,"n"),("+","i","1"))
    expect(more,("&&",("&&",("<","n",("lines.size",)),("<",(n,"first"),pos)),("!","crosses")))
    expect(inc,("++","n"))
    expect(cross,("=","crosses",("||",(n,"opaque"),(n,"broken"))))
    test,accept,reject=dispatch["inner"]
    expect(test,("ownsStyle",("stop.hasCaptured","1"),"crosses"))
    expect(unique(accept["inner"]),("=","covered",pos))
    flag,mask=reject["inner"]
    expect(flag,("=","row.broken",True))
    expect(mask,("fill",("+",("input.begin",),"row.first"),("+",("input.begin",),"row.end"),"32"))
    checked(stop["kind"]=="BreakStmt","one raw block owner")
    returned(b[-1],("resolve","lines","spans"))
    b=m["resolve"]
    external,edge,update=b[-6]["inner"][-1]["inner"]
    expect(external["inner"][0],(">=","span.last",("lines.size",)))
    checked(external["inner"][1]["kind"]=="ContinueStmt","synthetic fields have no parent edge")
    expect(init(edge,"edge"),(("operator[]","lines","span.first"),"through"))
    expect(update,("=","edge",("reach","edge","span.last")))
    item,span,flag,boundary,stop,issue,advance,forget,reset=b[-2]["inner"][-1]["inner"]
    expect(init(item,"r"), ("lines.at","i"))
    expect(span,("=","through",("reach","through","r.through")))
    expect(flag,("|=","fault",("literal","r.opaque","r.broken","r.unmatched")))
    successor=("lines.at",("+","i","1"))
    expect(init(boundary,"boundary"),("||",("||",("==",("+","i","1"),("lines.size",)),
            (successor,"table")),(successor,"opaque")))
    expect(stop["inner"][0],("!",("cut",("||",("||","boundary","r.table"),"r.opaque"),"i","through")))
    checked(stop["inner"][1]["kind"]=="ContinueStmt","do not publish inside a connected group")
    enabled,visit=issue["inner"]
    expect(enabled,"fault")
    start,_,cond,step,output=visit["inner"]
    expect(init(start,"j"),"first")
    expect(cond,("<=","j","i"))
    expect(step,("++","j"))
    row,emit=output["inner"]
    expect(init(row,"line"),("lines.at","j"))
    expect(emit["inner"][0],("report","fault","line.opaque",("==","line.first","line.end")))
    expect(emit["inner"][1],("result.append",("fields","line.first","line.end","line.table","line.columns")))
    expect(advance,("=","first",("+","i","1")))
    expect(forget,("=","through","0"))
    expect(reset,("=","fault",False))
    p=m["protect"]
    expect(init(p[1],"ranges"),("damaged","source","syntax",("&","tagBreaks"),"nullptr"))
    expect(init(p[2],"error"),"0")
    loop=p[3]["inner"]
    expect(loop[1]["inner"][0]["inner"][-1],("as_const","tagBreaks"))
    advance,hold,fold=loop[-1]["inner"]
    r=("operator[]","ranges","error")
    valid=("<","error",("ranges.size",))
    expect(advance["inner"][0],("&&",valid,("<",(r,"end"),"at")))
    expect(advance["inner"][1],("++","error"))
    expect(hold["inner"][0],("&&",valid,("<=",(r,"first"),"at")))
    checked(hold["inner"][1]["kind"]=="ContinueStmt","literal tag break")
    expect(fold,("operator=",("operator[]","source","at"),"32"))
    expect(p[4]["inner"][0],("ranges.isEmpty",))
    refresh,done=p[4]["inner"][1]["inner"]
    expect(refresh["inner"][0],("&&","syntax",("!",("tagBreaks.isEmpty",))))
    expect(refresh["inner"][1],("operator=",("*","syntax"),("shield","source")))
    checked(done["kind"]=="ReturnStmt","return after fresh projection")
    p=p[2:]
    expect(init(p[5],"copied"),"0")
    copy,before,after,lead,token,tail,save,move=p[6]["inner"][-1]["inner"]
    source=(("construct","QStringView","source"),"sliced")
    expect(copy,("operator+=","masked",(source,"copied",("-","range.first","copied"))))
    for node,name in ((before,"before"),(after,"after")):
        checked(expr(init(node,name))[:2]==("separate","range.cell"),"no paragraph boundary inside a cell")
    expect(lead["inner"][0],("&&","before",(">","range.first",("+","copied","1"))))
    expect(lead["inner"][1],("operator+=","masked","10"))
    whole,group,one=token["inner"]
    expect(whole,"range.rowColumns")
    raw,lead,shape=group["inner"]
    expect(init(raw,"raw"),(source,"range.first",("-","range.end","range.first")))
    expect(lead,("operator+=","masked",("raw.first",("-",((("tablePayload","raw"),"data"),),("raw.data",)))))
    expect(shape,("operator+=","masked",("operator+",("operator+","124","this.marker"),
                                         ("rect","range.rowColumns","124"))))
    expect(one,("operator+=","masked","this.marker"))
    expect(tail["inner"][0],"after")
    expect(tail["inner"][1],("operator+=","masked","10"))
    expect(save,("this.rows.append",("fields",("source.mid","range.first",("-","range.end","range.first")),"before","after","range.rowColumns")))
    expect(move,("=","copied","range.end"))
    expect(p[-3],("operator+=","masked",(source,"copied")))
    expect(p[-2]["inner"][0],"syntax")
    expect(p[-2]["inner"][1],("operator=",("*","syntax"),("shield","masked")))
    expect(p[-1],("operator=","source",("move","masked")))
    restore=m["restore"][-1]["inner"][-1]["inner"]
    expect(restore[0],("operator=","cursor",("doc.find","this.marker","cursor","default")))
    guard,group=restore[-4]["inner"]
    expect(guard,"line.rowColumns")
    table,merge,flag=group["inner"]
    expect(init(table,"grid"),("cursor.currentTable",))
    expect(merge["inner"][0],("&&","grid",("==",("grid.columns",),"line.rowColumns")))
    row,conditional,first,select=merge["inner"][1]["inner"]
    span,join=conditional["inner"]
    expect(span,("spanning","1",("grid.columns",)))
    expect(init(row,"row"),((("grid.cellAt",("cursor.position",)),"row"),))
    expect(join,("grid.mergeCells","row","0","1",("grid.columns",)))
    expect(first,("operator=","cursor",((("grid.cellAt","row","0"),"firstCursorPosition"),)))
    expect(select,("cursor.movePosition","EndOfBlock","KeepAnchor","default"))
    expect(flag,("repair.setProperty","LiteralTableRow",True))
    expect(restore[-3],("cursor.setBlockFormat","repair"))
    expect(restore[-2],("cursor.mergeBlockCharFormat","face"))
    expect(restore[-1],("cursor.insertText",("if",("&&",("cursor.currentTable",),("!","line.rowColumns")),
                       ("decode","line.text"),"line.text"),"face"))


def check_sheet(boundary,attachment):
    # The scanner itself is lowered by htmlmask.py. The table must use
    # the same exclusive end as the formula and repair paths.
    checked(len(boundary["close"])==3,"bounded stylesheet scanner")
    expect(init(attachment[10],"close"),((("construct","Markdown::StyleBoundary","source"),"close"),
           ("+","start",("open.capturedEnd","default"))))
    checked(early(attachment[11],"none")==("||",("!",("close.hasMatch",)),
          ("!=","close.past","end")),"no borrowing another stylesheet")


def check_snapshot():
    # The undo mirror consumes one anchor per owned rectangle. Clearing
    # span properties on a copied format does not merge physical cells.
    grid=methods("document/documentcopy.cpp","Markdown::(anonymous namespace)::DocumentCopy",{"grid":2})["grid"]
    outer=grid[2]["inner"]
    inner=unique(outer[-1]["inner"])["inner"]
    for loop,v,n in ((outer,"r","rows"),(inner,"col","columns")):
        expect(init(loop[0],v),"0")
        expect(loop[2],("<",v,("source."+n,)))
        expect(loop[3],("++",v))
    anchor,skip,merge,target,style,row,col,apply,copy=inner[-1]["inner"]
    expect(init(anchor,"cell"),("source.cellAt","r","col"))
    expect(skip["inner"][0],("||",("!=",("cell.row",),"r"),("!=",("cell.column",),"col")))
    checked(skip["inner"][1]["kind"]=="ContinueStmt","only copy an anchor once")
    spans=(("cell.rowSpan",),("cell.columnSpan",))
    expect(merge["inner"][0],("spanning",*spans))
    expect(merge["inner"][1],("table.mergeCells","r","col",*spans))
    expect(init(target,"target"),("table.cellAt","r","col"))
    expect(init(style,"style"),("cell.format",))
    expect(row,("style.clearProperty","TableCellRowSpan"))
    expect(col,("style.clearProperty","TableCellColumnSpan"))
    expect(apply,("target.setFormat","style"))
    expect(copy,("this.contents",("target.firstCursorPosition",),("cell.begin",),("cell.end",),"default"))


def extract_scopes():
    check_snapshot()
    attached=editor_declaration("../document/tablecss.cpp","TableCss::attached","FunctionDecl",
                                "attached",definition=True)
    check_sheet(methods("document/cssbalance.h","Markdown::StyleBoundary",{"close":1}),
                attached["inner"][-1]["inner"])
    check_rows(methods("document/markdownreader.cpp","Markdown::SourceLines",
                       {"damaged":4,"resolve":2,"protect":2,"restore":1,"shieldBlocks":2}))
    check_coordinates({**methods("editor/editor.h","Editor",{"writeCellRange":3}),
                       **methods("editor/bodyowners.h","Logical::BodyOwners",{"cell":4})})
    css=editor_declaration("../document/cssbalance.h","Markdown::closedCss","FunctionDecl","closedCss")
    returned(unique(css["inner"][-1]["inner"]),("scanCss","value",("defaultValue","QChar"),"nullptr"))
    scan=editor_declaration("../document/cssbalance.h","Markdown::scanCss","FunctionDecl","scanCss")
    return css_program(scan["inner"][-1]["inner"])+assembly()+tag_program()


def assembly():
    return """
Record Unit := unitOf {
  raw:Text; code:bool; grid:bool; structuralFault:bool; inlineFault:bool; last:nat
}.
Definition damaged u := literal (code u) (structuralFault u) (inlineFault u).
Definition output fault u := report fault (code u) (Nat.eqb (length (raw u)) 0).
Definition isolated u := orb (grid u) (code u).
Definition edge xs := match xs with []=>true | u::_=>isolated u end.
Definition stopAt i bound u xs := cut (orb (edge xs) (isolated u)) i (reach bound (last u)).
Fixpoint sweep i bound fault (pending xs:list Unit) :=
  match xs with
  | []=>[]
  | u::us=>
    let all:=pending++[u] in
    let d:=orb fault (damaged u) in
    if stopAt i bound u us
    then map (fun a=>(a,output d a)) all ++ sweep (S i) 0 false [] us
    else sweep (S i) (reach bound (last u)) d all us
  end.
Definition sourceRow header n := header+n+(if Nat.ltb 0 n then 1 else 0).
Definition fieldEdit text start before first removed value :=
  splice text (start+(before-first)) removed value.
"""

def check_tags(b):
    # Tags are matches in original input coordinates, not generated HTML.
    segments=b[14]["inner"][1]["inner"][2]["inner"][-1]["inner"][-1]["inner"]
    expect(segments[1]["inner"][0]["inner"][-1],("fields","raw","row.columns"))
    entry=expr(segments[-1])
    checked(entry[0]=="units.append" and entry[1][:6]==("fields",("+","row.first","part.first"),
            ("+","row.first","part.stop"),("part.literal",),False,True),"paragraph extent")
    emit,*math=b[17]["inner"][-1]["inner"]
    expect(emit["inner"][0],"formulas")
    expect(emit["inner"][1],("formulas.append",("fields","item.start","item.end","fieldDefault","fieldDefault")))
    expect(math[3]["inner"][0],("<","first","rowIndex"))
    expect(math[3]["inner"][1],("spans.append",("fields","first","rowIndex")))
    scan=b[25]["inner"][-1]["inner"]
    boundary,release=scan[1]["inner"]
    extent=((("construct","QStringView","lexical"),"sliced"),"r.first",("-","r.end","r.first"))
    expect(boundary,("||",("||","r.table","r.opaque"),((((extent,"trimmed"),),"isEmpty"),)))
    edge,definition,pop=release["inner"]
    expect(edge,("=","barrier","i"))
    checked([x["value"] for x in walk(definition) if x.get("kind")=="StringLiteral"]==
            ['"^(?:div|blockquote|pre|table|thead|tbody|tfoot|tr|th|td|ol|ul|li)$"'],"HTML block boundary")
    expect(pop["inner"][0],("&&",("!",("stack.isEmpty",)),
        ("!",((("blockTag.match",(("stack.last",),"first"),"default","default","default"),"hasMatch"),))))
    expect(pop["inner"][1],("=",(("operator[]","lines",(("stack.takeLast",),"second")),"broken"),True))
    expect(init(scan[6],"floor"),("if","r.table",("stack.size",),"0"))
    tag=scan[7]["inner"][1]["inner"][0]["inner"][-1]["inner"]
    cross=tag[1]["inner"][1]["inner"][-1]["inner"][1]["inner"]
    guard,loop=cross[-2]["inner"]
    expect(guard,"tagBreaks")
    start,_,keep,inc,record=loop["inner"]
    expect(init(start,"n"),"i")
    expect(keep,("<","n","j"))
    expect(inc,("++","n"))
    expect(record,("tagBreaks.append",(("lines.at","n"),"end")))
    expect(cross[-1],("spans.append",("fields","i","j")))
    expect(init(tag[2],"tag"),((("m.captured","3"),"toLower"),))
    expect(tag[3]["inner"][1]["inner"][0],("=","r.broken",True))
    expect(init(b[20],"styles"),"lexical")
    start,close,limit,loop,guard,end,flag,check,stop=tag[4]["inner"][1]["inner"]
    expect(init(start,"start"),("+","r.first",("m.capturedEnd","default")))
    expect(init(close,"close"),("styles.close","start"))
    pos="close.past"
    expect(init(limit,"crosses"),("&&","r.table",(">",pos,"r.end")))
    begin,_,cond,advance,step=loop["inner"]
    expect(init(begin,"n"),("+","i","1"))
    nth=("operator[]","lines","n")
    expect(cond,("&&",("&&",("<","n",("lines.size",)),("<",(nth,"first"),pos)),("!","crosses")))
    expect(advance,("++","n"))
    expect(step,("=","crosses",("||",("||",(nth,"opaque"),(nth,"table")),(nth,"broken"))))
    expect(guard["inner"][0],("!",("ownsStyle",("close.hasMatch",),"crosses")))
    reject,leave=guard["inner"][1]["inner"]
    expect(reject,("=","r.broken",True))
    checked(leave["kind"]=="ContinueStmt" and stop["kind"]=="BreakStmt","stylesheet boundary")
    expect(end,("=","styleEnd",pos))
    expect(flag,("=","r.stylesheet",True))
    css=check["inner"]
    expect(css[0],("!",("closedCss",((("construct","QStringView","lexical"),"sliced"),
                 "start",("-","close.first","start")))))
    loop=css[1]["inner"][0]["inner"]
    expect(init(loop[0],"n"),"i")
    nth=("operator[]","lines","n")
    expect(loop[2],("&&",("<","n",("lines.size",)),("<",(nth,"first"),"styleEnd")))
    expect(loop[-1],("=",(nth,"broken"),(">",(nth,"end"),(nth,"first"))))
    test,damage=tag[5]["inner"][-1]["inner"]
    expect(test,("!",("closedCss",("decodeEntities",("attribute.capturedView",("attribute.lastCapturedIndex",))))))
    expect(damage,("=","r.broken",True))
    open_,push,close=tag[-1]["inner"]
    expect(open_,((("m.capturedView","2"),"isEmpty"),))
    gate,append=unique(push["inner"])["inner"]
    expect(gate,("!","r.broken"))
    checked(any(x.get("name")=="append" for x in walk(append)) and
            [x["referencedDecl"]["name"] for x in walk(append) if x["kind"]=="DeclRefExpr"]==
            ["stack","tag","i"],"tag name and row saved together")
    cond,fail,accept=close["inner"]
    expect(cond,("!",("closesTag",(">",("stack.size",),"floor"),
                ("&&",("!",("stack.isEmpty",)),("operator==",(("stack.last",),"first"),"tag")),True)))
    expect(fail,("=","r.broken",True))
    pop,emit=accept["inner"]
    expect(init(pop,"first"),(("stack.takeLast",),"second"))
    expect(emit["inner"][0],("&&",(">","first","barrier"),("<","first","i")))
    expect(emit["inner"][1],("spans.append",("fields","first","i")))
    cond,reset=scan[-1]["inner"]
    expect(cond,("&&","r.table",(">",("stack.size",),"floor")))
    expect(reset["inner"][0],("=","r.broken",True))
    expect(reset["inner"][1],("stack.resize","floor"))
    expect(b[26]["inner"][-1],("=",(("operator[]","lines","tag.second"),"broken"),True))
    returned(b[27]["inner"][0]["inner"][0]["inner"][-1]["inner"][0],
        ("continuous",("==","r.first","r.end"),"r.opaque","r.broken","r.table","r.stylesheet"))
    row,lf,spelling,branch=b[31]["inner"][-1]["inner"]
    expect(init(row,"r"),("operator[]","lines","i"))
    expect(lf["inner"][0],"i")
    expect(lf["inner"][1],("operator+=","ordinary","10"))
    part=((("construct","QStringView","input"),"sliced"),"r.first",("-","r.end","r.first"))
    expect(init(spelling,"line"),part)
    enabled,keep,local=branch["inner"]
    expect(enabled,("operator()","continuous","r"))
    expect(keep,("operator+=","ordinary","line"))
    expect(local["inner"][0],("&&",("&&",("&&",("&&","r.table",("!","r.opaque")),("!","r.broken")),
                                    ("!","r.stylesheet")),("<","r.first","r.end")))
    expect(local["inner"][1],("fields.append","i"))
    expect(b[32]["inner"][1]["inner"][0]["inner"][-1],("as_const","fields"))
    selected,prefix,append=b[32]["inner"][-1]["inner"]
    expect(init(selected,"r"),("lines.at","i"))
    checked([n["value"] for n in walk(prefix) if n.get("kind")=="StringLiteral"]==['u"\\n\\nx "'],
            "one separate paragraph per cell")
    expect(prefix["inner"][0],"operator+=")
    expect(prefix["inner"][1],"ordinary")
    expect(append,("operator+=","ordinary",part))
    expect(init(b[33],"damage"),("inlineDamage","ordinary","spans"))
    expect(b[34]["inner"][-1]["inner"][1],("=",(("operator[]","lines","i"),"unmatched"),
                                           ("damage.testBit","i")))
    expect(b[35]["inner"][-1],("=",(("operator[]","lines",("fields.at","i")),"unmatched"),
                  ("damage.testBit",("+",("+",("lines.size",),"1"),("*","2","i")))))


def tag_program():
    return """
(* Tags have already been matched and case-folded. Identifiers are interned
   by equality; i is a row in the split field stream. A table's saved
   outer stack is never examined below its entry depth. *)
Inductive Tag := OpenTag (name i:nat) | EndTag (name i:nat)
  | BadTag (i:nat) | Attribute (i:nat) (attr:Text).
Record Tags := tags { pendingTags:list (nat*nat); faults:list nat; links:list (nat*nat) }.
Definition tagStep barrier st token :=
  let '(tags stack bad pairs):=st in
  match token with
  | OpenTag name i=>tags ((name,i)::stack) bad pairs
  | EndTag name i=>
    match stack with
    | []=>tags [] (i::bad) pairs
    | (top,origin)::xs=>
      if closesTag true (Nat.eqb top name) true
      then tags xs bad
         (if andb (Nat.ltb barrier origin) (Nat.ltb origin i)
          then (origin,i)::pairs else pairs)
      else tags stack (i::bad) pairs
    end
  | BadTag i=>tags stack (i::bad) pairs
  | Attribute i attr=>if closedCss attr then st else tags stack (i::bad) pairs
  end.
Fixpoint tagRun barrier st tokens :=
  match tokens with
  | []=>st
  | x::xs=>tagRun barrier (tagStep barrier st x) xs
  end.
Definition unfinished st := map (@snd nat nat) (pendingTags st)++faults st.
Definition cellTags barrier outer tokens :=
  let local:=tagRun barrier (tags [] [] []) tokens in
  tags (pendingTags outer) (unfinished local++faults outer) (links outer).
Fixpoint releaseTags (block:nat->bool) (stack:list (nat*nat)) (bad:list nat) :=
  match stack with
  | []=>([],bad)
  | (name,origin)::more=>if block name then (stack,bad)
                         else releaseTags block more (origin::bad)
  end.
Definition noteOpen barrier st (invalid:bool) name i :=
  if invalid then st else tagStep barrier st (OpenTag name i).
"""


def check_cursor(m):
    def is_mode(mode): return ("==","this.mode",mode)
    def assign(mode): return ("=","this.mode",mode)
    def state(node,mode):
        expect(node["inner"][0],is_mode(mode))
        return node["inner"][1]["inner"]
    q=("!",("this.quote.isNull",))
    returned(unique(m["eligible"]),("eligible",is_mode("Failed"),is_mode("Plain"),is_mode("Slash"),q))
    returned(unique(m["closed"]),("closed",is_mode("Plain"),is_mode("Slash"),q,("this.expected.isEmpty",)))
    failed,escape,comment,slash,normal=m["advance"]
    checked(early(failed,None)==is_mode("Failed"),"failure is sticky")
    reset,stop=state(escape,"Escape")
    expect(reset,assign("Plain"))
    returned(stop,None)
    close,star,stop=state(comment,"Comment")
    expect(close["inner"][0],("&&","this.star",("operator==","c","47")))
    expect(close["inner"][1],assign("Plain"))
    expect(star,("=","this.star",("operator==","c","42")))
    returned(stop,None)
    first,reset=state(slash,"Slash")
    expect(first["inner"][0],("operator==","c","42"))
    enter,clear,stop=first["inner"][1]["inner"]
    expect(enter,assign("Comment"))
    expect(clear,("=","this.star",False))
    returned(stop,None)
    expect(reset,assign("Plain"))
    test,skip,quoted=normal["inner"]
    expect(test,("operator==","c","92"))
    expect(skip,assign("Escape"))
    test,string,plain=quoted["inner"]
    expect(test,q)
    close,reset,line=unique(string["inner"])["inner"]
    expect(close,("operator==","c","this.quote"))
    expect(reset,("operator=","this.quote",("defaultValue","QChar")))
    expect(line["inner"][0],("operator==","c","10"))
    expect(line["inner"][1],assign("Failed"))
    test,enter,slash=plain["inner"]
    expect(test,("quoted",("c.unicode",)))
    expect(enter,("operator=","this.quote","c"))
    test,enter,group=slash["inner"]
    expect(test,("operator==","c","47"))
    expect(enter,assign("Slash"))
    define,cond,push,pop=group["inner"]
    expect(init(define,"close"),("cssCloser",("c.unicode",)))
    expect(cond,"close")
    expect(push,("operator+=","this.expected",("construct","QChar",("construct","char16_t","close"))))
    expect(pop["inner"][0],("cssEnd",("c.unicode",)))
    reject,fail,remove=unique(pop["inner"][1]["inner"])["inner"]
    expect(reject,("||",("this.expected.isEmpty",),("operator!=",("this.expected.back",),"c")))
    expect(fail,assign("Failed"))
    expect(remove,("this.expected.chop","1"))
