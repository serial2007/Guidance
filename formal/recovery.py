"""Actual path from a repair edit through both dispatches to installation.
A fresh Qt observation after the posted callback or after flush is never
identified with an earlier observation. Coordinates use half-open units.
"""
if __package__:
    from .gridrepair import grid_program
    from .frames import methods, init, expect, early, returned, arrow
    from .viewport import checked, expr, walk, strip, unique, lower
else:
    from gridrepair import grid_program
    from frames import methods, init, expect, early, returned, arrow
    from viewport import checked, expr, walk, strip, unique, lower


def table(b):
    return ((("construct","QTextCursor",b),"currentTable"),)


def stop(n, cause):
    checked(early(n,None)==cause,("unexpected return",expr(n["inner"][0]),cause))


def ingress(m):
    wire=strip(m["wirePageDocument"][7])
    changes=unique(strip(n) for n in wire["inner"] if strip(n)["kind"]=="LambdaExpr")["inner"][-1]["inner"]
    receipt,record=changes[-3:-1]
    expect(init(receipt,"change"),("this.page.history.recordInput","this.page.inputRange",
           "this.bodyBaseline.visible","pos","removed","added"))
    startBlock=("doc.findBlock","change.after")
    expect(record["inner"][0],("&&",("&&",("this.page.history.acceptsInput",),("&","affected","SourceLine")),
                                  ("sourceLine",startBlock)))
    expect(unique(record["inner"][1]["inner"]),("this.noteLiteralEdit",startBlock,("+","change.after","change.added")))
    start,advance,issue,more,keep,leave=m["noteLiteralEdit"]
    expect(init(start,"last"),"first")
    peer=("last.next",)
    expect(advance["inner"][0],("&&",("&&",("&&",("<=",("+",("last.position",),("last.length",)),"end"),
        ("sourceLine",peer)),("!",table("last"))),("!",table(peer))))
    expect(advance["inner"][1],("operator=","last",peer))
    expect(issue,("operator=","this.pendingSourceLine",("construct","QTextCursor","first")))
    expect(more["inner"][1],("this.pendingSourceLine.setPosition",("last.position",),"KeepAnchor"))
    expect(keep,("this.pendingSourceLine.setKeepPositionOnInsert",True))
    expect(leave,("this.leaveSourceLine",))
    neighbor,yes=m["repairNeighbour"]
    checked(early(neighbor,False)==("!",("sameVerbatim","row","peer")),"joined repair rows")
    returned(yes,("adjacent",True,("!=",table("peer"),"nullptr"),("!=", ("literalMarker",("peer.text",)),"0")))
    blocked,inactive,detached,here,capture,post=m["leaveSourceLine"]
    stop(blocked,("||",("||","this.loading",("this.inSource",)),("this.pendingSourceLine.isNull",)))
    stop(inactive,("!",("this.page.history.acceptsInput",)))
    expect(detached["inner"][0],("!=",("this.pendingSourceLine.document",),("this.page.document",)))
    returned(detached["inner"][1]["inner"][-1],None)
    caret=((("this.page.textCursor",),"block"),)
    stop(here,("hold",("!",("this.pendingSourceLine.hasSelection",)),("operator==",("this.pendingSourceLine.block",),caret)))
    expect(init(capture,"left"),("exchange","this.pendingSourceLine",("defaultValue","QTextCursor")))
    fn,delay,receiver,action=strip(post)["inner"]
    expect(fn,"singleShot")
    expect(delay,"0")
    expect(receiver,"this")
    t=strip(action)["inner"][-1]["inner"]
    stop(t[0],("||",("||",("||","this.loading",("this.inSource",)),("left.isNull",)),
               ("!=",("left.document",),("this.page.document",))))
    find=(("left.document",),"findBlock")
    expect(init(t[1],"b"),(find,("left.selectionStart",)))
    expect(init(t[2],"tail"),(find,("left.selectionEnd",)))
    stop(t[3],("||",("!",("b.isValid",)),("!",("tail.isValid",))))
    test,rearm=t[4]["inner"]
    expect(test,("hold",("operator==","b","tail"),("operator==","b",caret)))
    expect(rearm["inner"][0],("operator=","this.pendingSourceLine","left"))
    returned(rearm["inner"][1],None)
    expect(init(t[6],"grid"),table("first"))
    stop(t[7],("!",("canRestore",("!=","grid","nullptr"),("operator!=","first","last"),("!=","grid",table("last")))))
    expect(init(t[8],"literal"),("sourceLine","b"))
    cond,adj=t[9]["inner"]
    expect(cond,("&&",("&&",("&&","literal",("!","grid")),("operator==","first","last")),
                 ("!",("literalMarker",("b.text",)))))
    for loop,(name,direction) in zip(adj["inner"],(("first","previous"),("last","next"))):
        test,move=loop["inner"]
        expect(test,("repairNeighbour",name,(name+"."+direction,)))
        expect(move,("operator=",name,(name+"."+direction,)))
    dispatch,call=t[10]["inner"]
    expect(dispatch,("&&",("&&","literal","grid"),("literalTableRow","first")))
    returned(call,("this.restoreLiteralRow",("*","grid"),"first"))
    t=t[:10]+t[11:]
    stop(t[10],("&&",("&&","literal",("!","grid")),("this.restoreTableRows","first","last")))
    t=t[:10]+t[11:]
    expect(init(t[10],"multiple"),("operator!=","first","last"))
    expect(init(t[11],"spelling"),("if","multiple",("captureUnits",("first.document",),("first.position",),
         ("-",("-",("+",("last.position",),("last.length",)),"1"),("first.position",))),("first.text",)))
    expect(init(t[14],"incomplete"),("&&",("inspectAlone",("!=","grid","nullptr"),"multiple"),
          ("!",((("damaged",("this.bodyOwners.contextual","spelling"),"default"),"isEmpty"),))))
    gate,seek,rest=t[15]["inner"]
    expect(gate,("&&","literal","incomplete"))
    expect(init(seek["inner"][0],"other"),("this.pairedLiteral","b"))
    stop(seek["inner"][1],("||",("!",("other.isValid",)),table("other")))
    expect(seek["inner"][4],("=","multiple",True))
    expect(seek["inner"][5],("this.flushContent",False))
    a=(arrow("a","raw"),"first")
    z=(arrow("z","raw"),"last")
    expect(seek["inner"][-1],("operator=","spelling",("this.markdown.mid",a,("-",z,a))))
    stop(rest,("&&",("!","literal"),("!","incomplete")))
    test,expand=t[16]["inner"]
    expect(test,("&&",("&&","literal",("!","grid")),("!","incomplete")))
    flush,check,call,span=expand["inner"]
    expect(flush,("this.flushContent",False))
    stop(check,("||",("||",("!",("first.isValid",)),("!",("last.isValid",))),
         ("!=",("first.document",),("this.page.document",))))
    expect(call,("this.expandRepair","first","last","spelling"))
    expect(span,("=","multiple",("operator!=","first","last")))
    return t[:16]+t[17:]


def decode(t, reader):
    expect(init(t[16],"parsed"),("this.readRepair","first",("if","grid",("encode","spelling"),"spelling"),
         ("!=","grid","nullptr")))
    stop(t[17],("!",("parsed.operator bool",)))
    gate,branch,plain=reader[2]["inner"]
    expect(gate,"grid")
    expect(plain,("this.importBody",("parsed.get",),("this.bodyOwners.contextual","spelling"),("defaultValue","const QString"),
                  "default","default","default","default"))
    b=branch["inner"]
    checked(len(b)==14,"cell decode steps")
    call=strip(b[2])["inner"]
    expect(call[0],"this.importBody")
    expect(call[1],("&","host"))
    checked([n["value"] for n in walk(call[2]) if n["kind"]=="StringLiteral"]==
            ['"| h |\\n|---|\\n| "','\" |\"'],"one-cell inline host")
    context,host=strip(call[2])["inner"]
    expect(context,"this.bodyOwners.contextual")
    plus,left,right=strip(host)["inner"]
    expect(plus,"operator+")
    expect(strip(left)["inner"][-1],"spelling")
    def unresolved(node,cause):
        checked(early(node,("defaultValue","std::shared_ptr<QTextDocument>"))==cause,"unresolved cell")
    expect(init(b[3],"tables"),("tables",("&","host")))
    unresolved(b[4],("||",("tables.isEmpty",),("!",("cellReady",("tables.size",),
             ((("tables.first",),"rows"),),((("tables.first",),"columns"),)))))
    expect(init(b[5],"cell"),((("tables.first",),"cellAt"),"1","0"))
    expect(init(b[6],"block"),((("cell.firstCursorPosition",),"block"),))
    unresolved(b[7],("!",("cellResolved",("operator==","block",((("cell.lastCursorPosition",),"block"),)),
          ("sourceLine","block"))))
    expect(b[10],("format.setAlignment",((("first.blockFormat",),"alignment"),)))
    expect(b[11]["inner"][1],("format.setProperty","ColumnAlignment",((("first.blockFormat",),"property"),"ColumnAlignment")))
    expect(b[12],("out.setBlockFormat","format"))
    start,_,valid,step,write=b[13]["inner"]
    expect(init(start,"it"),("block.begin",))
    expect(valid,("!",("it.atEnd",)))
    expect(step,("operator++","it"))
    expect(write,("out.insertText",((("it.fragment",),"text"),),((("it.fragment",),"charFormat"),)))

    expect(reader[3],("this.spaceParagraphs",("parsed.get",)))
    expect(strip(reader[4])["inner"][0],"normalizeHeadings")
    expect(reader[5],("applyFormats",("construct","QTextCursor",("parsed.get",)),
        ("this.scriptFontChanges",("parsed.get",),("this.defaultScriptFonts",),"default","default","default"),"default"))
    expect(reader[6],("this.applyDocumentZoom",("factor",("this.page.document",)),("parsed.get",)))
    returned(reader[7],"parsed")

def install(t,part):
    parsed=arrow("parsed","begin")
    stop(t[18],("!",("replace","literal",("sourceLine",(parsed,)),("!","multiple"),(arrow("parsed","blockCount"),))))
    expect(t[20]["inner"][0],"literal")
    expect(t[20]["inner"][1],("this.flushContent",False))
    caret=((("this.page.textCursor",),"block"),)
    stop(t[21],("||",("||",("!",("first.isValid",)),("!",("last.isValid",))),
       ("!",("current",("==",("first.document",),("this.page.document",)),("==","grid",table("first")),
       ("||","multiple",("operator==",("first.text",),"spelling")),
       ("&&",("!","multiple"),("operator==","first",caret))))))
    for stmt,name,obj in [(22,"guard","this.loading"),(23,"automatic","this.page.history.automatic")]:
        checked(list(map(expr,init(t[stmt],name)["inner"]))==[obj,True],"only update the projection")
    expect(init(t[24],"keep"),("keepTextView","this.page"))
    hidden,branch=t[25]["inner"]
    expect(hidden,("&&",("&&","literal",("!","grid")),("this.bodyOwners.hides","first")))
    end,loop,release,project=branch["inner"]
    expect(init(end,"end"),"first")
    expect(loop["inner"][0],("&&",("operator!=","end","last"),("this.bodyOwners.hides",("end.next",))))
    expect(loop["inner"][1],("operator=","end",("end.next",)))
    expect(init(release["inner"][0],"row"),"end")
    expect(release["inner"][2],("operator!=","row","last"))
    advance,reset=release["inner"][-1]["inner"]
    expect(advance,("operator=","row",("row.next",)))
    expect(reset["inner"][0],("&&",("==",("row.length",),"1"),("sourceLine","row")))
    cursor,style,face=reset["inner"][1]["inner"]
    expect(init(cursor,"c"),"row")
    expect(style,("c.setBlockFormat",("standardParagraphFormat",("this.page.document",))))
    expect(face,("c.setBlockCharFormat",("rect",)))
    returned(project,("this.installDefinition","first","end"))
    checked([(x["name"],expr(x["inner"][0])) for x in t[26]["inner"]]==
          [("row",("first.blockNumber",)),("at",("first.position",))],"begin on the first physical row")
    expect(init(t[27],"removed"),("-",("-",("+",("last.position",),("last.length",)),"1"),"at"))
    checked(expr(init(t[28],"part"))[:4]==("fields","row",("last.blockNumber",),"parsed"),"target interval")
    expect(init(t[29],"affected"),("fields","row",("+","row",("part.count",))))
    expect(t[30],("this.page.history.foldProjection","row",("+",("-","part.last","row"),"1"),("part.count",),
            ("&&",("!","grid"),("closedRun",(parsed,),("part.count",)))))
    expect(t[31],("this.replaceSection","part",False))
    expect(t[32],("this.page.codeScroll.fences.change",("this.page.document",),"at",
         ("-",(arrow("parsed","characterCount"),),"1")))
    expect(t[33],("this.page.updateCodeGutter",))
    expect(t[34]["inner"][0],("||","multiple",("verbatim",(parsed,))))
    checked([expr(n)[0] for n in t[34]["inner"][1]["inner"]]==
            ["this.applyCodeFont","this.normalizeBlockBackgrounds","this.applyCodeHighlighting"],"update order")
    expect(t[35],("this.page.reflowLayout",))
    expect(t[36],("this.draft.invalidate",))
    expect(t[37]["inner"][0],"literal")
    prev,update,rebind=t[37]["inner"][1]["inner"]
    expect(init(prev,"visible"),"this.bodyBaseline.visible.text")
    expect(update,("visible.replace","at","removed",("part.text",)))
    expect(rebind,("this.deferBodyExport","visible","default","default"))
    expect(t[38],("this.updateContext",))
    expect(init(part[0],"doc"),("this.page.document",))
    expect(init(part[2],"next"),("operator*","part.document"))
    expect(init(part[4],"c"),("doc.findBlockByNumber","start"))
    expect(init(part[5],"end"),("doc.findBlockByNumber","last"))
    expect(part[6],("c.setPosition",("-",("+",("end.position",),("end.length",)),"1"),"KeepAnchor"))
    expect(init(part[7],"section"),("this.page.history.expectSection","c","next"))
    expect(part[8],("c.beginEditBlock",))
    expect(part[9],("c.removeSelectedText",))
    gate,structured,flat=part[11]["inner"]
    expect(gate,"structured")
    expect(structured["inner"][-1],("c.insertFragment",("construct","QTextDocumentFragment",("&","next"))))
    expect(flat["inner"][-1]["inner"][-1]["inner"][-1]["inner"][-1],
           ("c.insertText",("run.text",),("run.charFormat",)))
    expect(part[12],("c.endEditBlock",))
    stop(part[13],("!","finish"))


def check_fold(steps):
    stop(steps[0],("||",("||",("||",("||",("!",("this.doc.operator bool",)),("this.past.isEmpty",)),
        ("<","count","1")),("&&",("==","count","1"),("!","closed"))),"this.restoring"))
    expect(init(steps[1],"prior"),("this.past.last",))
    expect(init(steps[3],"start"),("qMin","first","prior.block"))
    expect(init(steps[4],"stop"),("qMax",("+","first","count"),("+","prior.block","prior.replaceCount")))
    stop(steps[5],(">","stop",(arrow("this.doc","blockCount"),)))
    width=("-","stop","start")
    expect(steps[6],("=","closed",("&&","closed",("closedRun",(arrow("this.doc","findBlockByNumber"),"start"),width))))
    expect(steps[7],("+=","nextCount",("-",width,"count")))
    expect(steps[8],("=","count",width))
    expect(steps[9],("=","first","start"))
    expect(steps[12],("part.setUndoRedoEnabled",False))
    expect(steps[16],("range.restore",("&","part")))
    expect(steps[18],("-=","old.block","first"))
    expect(steps[19],("old.restore",("&","part")))
    expect(init(steps[20],"expanded"),("capture",("&","part"),"0","prior.anchor","prior.position",
        ("part.blockCount",),"nextCount",("&&","closed",("closedRun",("part.begin",),("part.blockCount",)))))
    for copy,name in zip(steps[22:28],["origins","serialized","restoredStop","requiredStop","input","view"],strict=True):
        op="=" if name in ("restoredStop","requiredStop") else "operator="
        expect(copy,(op,"expanded."+name,"prior."+name))
    expect(steps[28],("operator=","prior",("move","expanded")))


def verify_window(stmts):
    # Growing an interpretation window must not grow the authorized
    # source edit. Walk only adjacent physical owners on this version.
    basis,ends,guard,reader,earlier,later,emit=stmts
    stop(basis,("||",("!",("this.bodyBasis.operator bool",)),
         ("!",("sameSnapshot",(arrow("this.bodyBasis","text"),),"this.markdown"))))
    def extent(name):
        return ("-",("+",(name+".position",),(name+".length",)),"1")
    for decl,name,host in zip(ends["inner"],("a","z"),("first","last")):
        checked(decl["name"]==name,"scope owner")
        expect(decl["inner"][-1],("this.bodyOwners.lineAt",(host+".position",)))
    left=(arrow("a","raw"),"first")
    right=(arrow("z","raw"),"last")
    validity=("||",("||",("||",("!",("a.operator bool",)),("!",("z.operator bool",))),
                       arrow("a","fence")),arrow("z","fence"))
    validity=("||",validity,("!=",(arrow("a","body"),"first"),("first.position",)))
    validity=("||",validity,("!=",(arrow("z","body"),"last"),extent("last")))
    actual=((("construct","QStringView","this.markdown"),"sliced"),left,("-",right,left))
    stop(guard,("||",("||",validity,("<",right,left)),("operator!=",actual,"spelling")))
    barrier,find,check,keep=init(reader,"neighbour")["inner"][-1]["inner"]
    empty=("defaultValue","std::optional<Logical::BodyOwners::Line>")
    checked(early(barrier,empty)==("||",("||",("||",("||",("!",("b.isValid",)),("==",("b.length",),"1")),
            table("b")),("verbatim","b")),("horizontalRule","b")),"closed islands")
    expect(init(find,"owner"),("this.bodyOwners.lineAt",("b.position",)))
    checked(early(check,empty)==("||",("||",("||",("!",("owner.operator bool",)),arrow("owner","fence")),
          ("!=",(arrow("owner","body"),"first"),("b.position",))),
          ("!=",(arrow("owner","body"),"last"),extent("b"))),"exact body")
    returned(keep,"owner")
    for loop,name,host,dir_,out,l,r in [
        (earlier,"earlier","first","previous","a","earlier","a"),
        (later,"later","last","next","z","z","later")]:
        decl,cond,block=loop["inner"]
        peer=(host+"."+dir_,)
        expect(init(decl,name),("operator()","neighbour",peer))
        expect(cond,(name+".operator bool",))
        gap,move,bind=block["inner"]
        expect(gap["inner"][0],("!=",("+",(arrow(l,"raw"),"last"),"1"),(arrow(r,"raw"),"first")))
        checked(gap["inner"][1]["kind"]=="BreakStmt","stop at nonadjacent owners")
        expect(move,("operator=",host,peer))
        expect(bind,("operator=",out,name))
    expect(emit,("operator=","spelling",("this.markdown.mid",left,("-",right,left))))


def extract_recovery():
    m=methods("editor/editor.h","Editor",{"restoreTableRows":2,"installTableRows":6,"restoreLiteralRow":2,
              "writeLiteralRow":3,"describeBodyInput":1,"documentCursorMap":0,"noteLiteralEdit":2,"leaveSourceLine":0,
              "replaceSection":2,"repairNeighbour":2,"readRepair":3,"wirePageDocument":1,"expandRepair":3})
    verify_window(m["expandRepair"])
    t=ingress(m)
    decode(t,m["readRepair"])
    install(t,m["replaceSection"])
    check_fold(methods("editor/undohistory.h","UndoHistory",{"foldProjection":4})["foldProjection"])
    m.update(methods("editor/bodyowners.h","Logical::BodyOwners",{"bind":5,"constrainFrameStarts":3}))
    return program+grid_program(m)


program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender ScopeProgram ScopeNative RepairKernel.
Inductive Result := Wait | Stale | Stay | Install.
Inductive Effect := Parse | Flush | Fold | Replace | Index | Gutter
  | Font | Background | Highlight | Layout | Invalidate | Bind | Context.
Definition effects (literal code multiple:bool) :=
  [Parse]++(if literal then [Flush] else [])++
  (Fold::Replace::Index::Gutter::[])++
  (if orb multiple code then Font::Background::Highlight::[] else [])++
  (Layout::Invalidate::[])++(if literal then [Bind] else [])++[Context].
Record Event := event {
  live:bool; single:bool; onRow:bool; delivered:bool; backOnRow:bool;
  cell:bool; otherFrame:bool; detached:bool;
  owner:bool; unchanged:bool; refocused:bool
}.
Definition admission e :=
  if negb (live e) then Stale else
  if hold (single e) (onRow e) then Wait else
  if negb (delivered e) then Stale else
  if hold (single e) (backOnRow e) then Wait else
  if negb (canRestore (cell e) (negb (single e)) (otherFrame e)) then Stale else Install.
Definition fresh e := current (negb (detached e)) (owner e)
            (orb (negb (single e)) (unchanged e)) (andb (single e) (refocused e)).
Definition install e wasLiteral nowLiteral count :=
  if replace wasLiteral nowLiteral (single e) count
  then if fresh e then Install else Stale else Stay.
Definition revisit e (incomplete paired:bool) tables rows columns singleton nowLiteral count :=
  match admission e with
  | Install=>
    if andb (inspectAlone (cell e) (negb (single e))) incomplete
    then if paired then
           if current (negb (detached e)) (owner e) true false then Install else Stale
         else Stay
    else if cell e then
           if andb (cellReady tables rows columns) (cellResolved singleton nowLiteral)
           then install e true nowLiteral count else Stay
         else install e true nowLiteral count
  | other=>other end.
Definition bodySlice first lastPos lastLen := (first,lastPos+lastLen-1-first).
Definition mirror (s:Text) first lastPos lastLen fresh :=
  let '(pos,n):=bodySlice first lastPos lastLen in splice s pos n fresh.
"""
