"""Check the native exit paths. Widget geometry and mutable Qt handles are
observations. Source, projection, undo state and the two offsets of the first
authorized write remain distinct in the extracted transition."""
if __package__:
    from .frames import methods, init, expect, early, returned, arrow
    from .viewport import checked, expr, walk, strip, unique
else:
    from frames import methods, init, expect, early, returned, arrow
    from viewport import checked, expr, walk, strip, unique


def extract_exit():
    rows=methods("editor/writingpage.h","WritingPage",
                 {"leaveTable":1,"navigateAfter":1,"mousePressEvent":1})
    rows.update(methods("editor/editor.h","Editor",
                {"eventFilter":2,"extraTools":1,"projectCodeStop":1,"mirrorStop":3,"releaseCodeStop":1,"writeAtStop":2,"describeBodyInput":1}))
    return verify(rows)


def cursor(block):
    return ("construct","QTextCursor",block)


def verify(m):
    wiring=unique(strip(n) for n in m["extraTools"] if
                  any(x.get("name")=="openCodeStop" for x in walk(n)))
    assign,target,callback=wiring["inner"]
    expect(assign,"operator=")
    expect(target,"this.page.openCodeStop")
    expect(unique(strip(callback)["inner"][-1]["inner"]),("this.projectCodeStop","edge"))
    key=m["eventFilter"][-2]
    checked(early(key,("this.page.navigateAfter",("this.page.textCursor",)))==
            ("&&",("||",("==",("key.key",),"Key_Return"),("==",("key.key",),"Key_Enter")),
             ("operator==","mods","ControlModifier")),"both Enter keys")
    calls=[]
    for node in walk({"inner":m["mousePressEvent"]}):
        if node.get("kind")!="IfStmt": continue
        body=node["inner"][-1]
        if body["kind"]!="CompoundStmt" or len(body.get("inner",[]))!=3: continue
        call,accept,done=body["inner"]
        if accept.get("kind")!="CXXMemberCallExpr" or done["kind"]!="ReturnStmt": continue
        try:
            name=expr(call)
        except ValueError:
            continue
        if name[0] not in ("this.navigateAfter","this.leaveTable"): continue
        expect(accept,("event.accept",))
        returned(done,None)
        calls.append((expr(node["inner"][0]),name))
    y=("pos.y",)
    checked(calls==[
        (("&&",("&&",("line.isValid",),(">=",y,("line.top",))),("<=",y,("line.bottom",))),
         ("this.leaveTable","table")),
        (("&&",("&&",("line.isValid",),(">=",y,("line.top",))),("<=",y,("line.bottom",))),
         ("this.leaveTable",((cursor(("before.previous",)),"currentTable"),))),
        (("&&",("&&",("&&",("left.isValid",),("right.isValid",)),(">",y,("left.bottom",))),
          ("<",y,("right.top",))),("this.navigateAfter","previous")),
        (("||","beside","below"),("this.navigateAfter","hit"))],calls)

    doc=("this.document",)
    owner,last,end,guard,at,dest,valid,locate=m["leaveTable"]
    checked(early(owner,False)==("||",("!","table"),("!=",("table.document",),doc)),"frame owner")
    expect(init(last,"last"),("table.lastPosition",))
    expect(init(end,"end"),("-",((doc,"characterCount"),),"1"))
    checked(early(guard,False)==("!",("canLand","last","end")),"closing sentinel")
    expect(init(at,"at"),("construct","int",("afterFrame","last","end")))
    expect(init(dest,"destination"),((doc,"findBlock"),"at"))
    checked(early(valid,False)==("||",("||",("!",("destination.isValid",)),
            ("!=",("destination.position",),"at")),((cursor("destination"),"currentTable"),)),"outside")
    returned(locate,("locate",("*","this"),cursor("destination"),"Reveal"))

    frame,start,code,run,edge,fallback,scan,nxt,existing,attach,done=m["navigateAfter"]
    table,present,leave=frame["inner"]
    expect(init(table,"table"),("from.currentTable",))
    expect(present,"table")
    returned(leave,("this.leaveTable","table"))
    expect(init(start,"start"),("from.block",))
    checked(early(code,False)==("!",("code","start")),"source row is not a fence")
    expect(init(run,"run"),("this.codeScroll.fences.span",("start.blockNumber",)))
    expect(init(edge,"edge"),("if",("run.valid",),((doc,"findBlockByNumber"),("-","run.end","1")),"start"))
    expect(fallback["inner"][0],("!",("sameCodeBlock","start","edge")))
    expect(fallback["inner"][1],("operator=","edge","start"))
    checked(scan["kind"]=="WhileStmt","walk owner")
    expect(scan["inner"][0],("sameCodeBlock","edge",("edge.next",)))
    expect(scan["inner"][1],("operator=","edge",("edge.next",)))
    expect(init(nxt,"next"),("edge.next",))
    checked(early(existing,("locate",("*","this"),cursor("next"),"Reveal"))==
            ("!",("needsStop",("next.isValid",),("verbatim","next"),("horizontalRule","next"))),"reuse")
    expect(attach["inner"][0],("this.openCodeStop.operator bool",))
    expect(attach["inner"][1],("operator()","this.openCodeStop","edge"))
    returned(done,True)

    # The dirty branch completes the preceding input before observing
    # the source endpoint. The projection itself may not call a writer.
    mode,pending,document,check,tail,target,move,pos,scope,reveal=m["projectCodeStop"]
    checked(early(mode,None)==("||",("||","this.loading",("this.inSource",)),("this.page.isReadOnly",)),"edit view")
    expect(pending["inner"][0],"this.contentDirty")
    expect(pending["inner"][1],("this.flushContent",False))
    expect(init(document,"doc"),("this.page.document",))
    checked(early(check,None)==("||",("||",("||",("!",("edge.isValid",)),("!=",("edge.document",),"doc")),
             ("!",("code","edge"))),((cursor("edge"),"currentTable"),)),"revalidate")
    expect(init(tail,"terminal"),("!",((("edge.next",),"isValid"),)))
    expect(init(target,"after"),"edge")
    expect(move,("after.movePosition","EndOfBlock","default","default"))
    expect(init(pos,"end"),("after.position",))
    lock,auto,old,inject,layout,restore,sync,save=scope["inner"]
    for item,var,field in [(lock,"guard","this.loading"),(auto,"automatic","this.page.history.automatic")]:
        ctor=init(item,var)
        checked(ctor["type"]["qualType"]=="QScopedValueRollback<bool>" and
                list(map(expr,ctor["inner"]))==[field,True],"display only")
    expect(init(old,"modified"),("doc.isModified",))
    expect(inject,("after.insertBlock",("standardParagraphFormat","doc"),("storedProseFont",("edge.blockFormat",))))
    # Apply the same one-block grid as a local input. The temporary
    # paragraph must be laid out under the automatic guard before reveal.
    first=("after.block",)
    expect(layout,("this.page.stabilizeBodyLines",first,((first,"next"),),*("default",)*5))
    expect(restore,("doc.setModified","modified"))
    expect(sync,("this.mirrorStop","end",True,"terminal"))
    expect(save,("operator=","this.projectedStop","after"))
    document,stop,change,drop,visible,insert,mirror=m["mirrorStop"]
    expect(stop,("this.page.history.noteStop","at","insert"))
    expect(init(document,"doc"),("this.page.document",))
    expect(change,("this.page.codeScroll.fences.change","doc","at",("construct","int","insert")))
    expect(drop,("this.draft.invalidate",))
    expect(init(visible,"visible"),"this.bodyBaseline.visible.text")
    expect(insert["inner"][0],"insert")
    expect(insert["inner"][1],("visible.insert","at","10"))
    expect(insert["inner"][2],("visible.remove","at","1"))
    cond,append,inside=mirror["inner"]
    expect(cond,"terminal")
    checked(list(map(expr,append["inner"]))==[
        ("operator=","this.uneditedBody",("this.page.history.deferredBaseline",)),
        ("operator=","this.uneditedOrigins","this.page.history.origins"),
        ("this.bodyBaseline.reset",("move","visible"),("defaultValue","QString")),
        ("this.bodyOwners.setTerminal",("if","insert",("construct","int",("this.markdown.size",)),("-","1")))],"append mirror")
    expect(inside["inner"][0],("this.deferBodyExport","visible","default","default"))
    expect(reveal,("locate",("*","this.page"),"after","Reveal"))
    checks=m["releaseCodeStop"]
    checked(len(checks)==24,"one display-only removal")
    checked(early(checks[7],None)==("!=", "at", ("this.page.history.currentStop",)), "matching display offset")
    expect(checks[8],("operator=","this.projectedStop",("defaultValue","QTextCursor")))
    checks=checks[:7]+checks[9:]
    checked(early(checks[0],None)==("||",("||",("this.projectedStop.isNull",),"this.loading"),
          ("!",("this.page.history.acceptsInput",))),"attached caret")
    expect(init(checks[1],"current"),("this.page.textCursor",))
    checked(early(checks[2],None)==("&&",("!","replay"),("||",("current.hasSelection",),
        ("operator==",("current.block",),("this.projectedStop.block",)))),"hold caret")
    expect(init(checks[3],"old"),"this.projectedStop")
    expect(init(checks[4],"doc"),("this.page.document",))
    block=("old.block",)
    checked(early(checks[5],None)==("||",("||",("||",("||",("!=",("old.document",),"doc"),
        "this.contentDirty"),("!=",((block,"length"),),"1")),("!",("code",((block,"previous"),)))),
        ("!",("old.atBlockStart",))),"remove only the unused display seam")
    expect(init(checks[6],"at"),("-",("old.position",),"1"))
    expect(init(checks[7],"terminal"),("!",((((block,"next"),),"isValid"),)))
    expect(init(checks[8],"keep"),("keepTextView","this.page"))
    for i,var,field in [(9,"guard","this.loading"),(10,"automatic","this.page.history.automatic")]:
        ctor=init(checks[i],var)
        checked(ctor["type"]["qualType"]=="QScopedValueRollback<bool>" and
                list(map(expr,ctor["inner"]))==[field,True],"not user backspace")
    expect(init(checks[11],"modified"),("doc.isModified",))
    expect(init(checks[12],"left"),((block,"previous"),))
    expect(init(checks[13],"paragraph"),("left.blockFormat",))
    expect(init(checks[14],"face"),("left.charFormat",))
    expect(checks[15],("old.beginEditBlock",))
    expect(checks[16],("old.deletePreviousChar",))
    for i,kind,name in [(17,"BlockFormat","paragraph"),(18,"BlockCharFormat","face")]:
        expect(checks[i]["inner"][0],("operator!=",("old."+kind[0].lower()+kind[1:],),name))
        expect(checks[i]["inner"][1],("old.set"+kind,name))
    expect(checks[19],("old.endEditBlock",))
    expect(checks[20],("doc.setModified","modified"))
    expect(checks[21],("this.mirrorStop","at",False,"terminal"))
    gate,store=m["describeBodyInput"][14]["inner"]
    expect(gate,("&&",("!",("writing.operator bool",)),("!",arrow("gap","removed"))))
    expect(store,("operator=","writing",("this.writeAtStop",("operator*","gap"),"first")))
    guards=m["writeAtStop"]
    none=("defaultValue","std::optional<Written>")
    checked(early(guards[0],none)==("||",("||",("||",("||",("!","g.start"),("!","g.before")),
            ("!=",("first.position",),"g.start")),("!",("bodyLine","first"))),("sourceLine","first")),"root text")
    expect(init(guards[1],"stop"),("+","g.start","g.length"))
    expect(init(guards[2],"last"),((("this.page.document",),"findBlock"),"stop"))
    checked(early(guards[3],none)==("||",("||",("!",("last.isValid",)),
             ("!=",("-",("+",("last.position",),("last.length",)),"1"),"stop")),
             ((cursor("last"),"currentTable"),)),"exact tail")
    expect(init(guards[4],"base"),"this.bodyBaseline.visible")
    expect(init(guards[5],"prior"),("first.previous",))
    checked(early(guards[6],none)==("||",("!",("prior.isValid",)),
          ("!=",("base.original",("-","g.start","1")),("-","g.before","1"))),"original separator")
    expect(init(guards[7],"frame"),((cursor("prior"),"currentTable"),))
    condition,onTable,onCode=guards[10]["inner"]
    expect(condition,("&&","frame",("==",("+",("frame.lastPosition",),"1"),"g.start")))
    expect(onTable["inner"][0],("=","at",("this.bodyOwners.frameEnd",
           ("base.original",("-",("frame.firstPosition",),"1")),("*","frame"))))
    expect(onTable["inner"][2],("operator=","added",("writeAfterTable","first","last","this.page.pureMarkdown")))
    test,code,other=onCode["inner"]
    expect(test,("code","prior"))
    returned(other,none)
    owner,bound,feeds,choose,add=code["inner"]
    expect(init(owner,"owner"),("this.bodyOwners.lineAt",("-","g.before","1")))
    checked(early(bound,none)==("||",("||",("||",("!",("owner.operator bool",)),("!",arrow("owner","fence"))),
            ("<",arrow("owner","closingEnd"),"0")),("!=",(arrow("owner","body"),"last"),
            ("-","g.before","1"))),"verified closing fence")
    expect(init(feeds,"feeds"),(("end","Code"),"separators"))
    terminal,atEnd,inside=choose["inner"]
    expect(terminal,("==","g.before",("base.text.size",)))
    expect(atEnd["inner"][0],("=","at",("construct","int",("this.markdown.size",))))
    expect(inside["inner"][0],("=","at",("construct","int",("this.markdown.indexOf","10",
           arrow("owner","closingEnd"),"default"))))
    expect(add,("operator=","added",("operator+",("rect","feeds","10"),
          ("writeBlocks","first","last","this.page.pureMarkdown","default"))))
    # All remaining spacing decisions are about the inserted spelling.
    writes=[expr(n["inner"][0]) for n in walk(guards[11]) if n.get("opcode") in ("=","++","--")]
    checked("at" not in writes,"spacing may not move the source boundary")
    returned(m["writeAtStop"][-1],("construct","Written",("fields","g.before","0","g.length",
             "at","at",("move","added"),*("fieldDefault",)*4,("defaultValue","std::shared_ptr<const Boundary>"))))
    return program


program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender TypingProgram.
Inductive Following := EndOfView | ProtectedRow | RuleRow | Editable.
Definition createStop following :=
 match following with
 | EndOfView => needsStop false false false
 | ProtectedRow => needsStop true true false
 | RuleRow => needsStop true false true
 | Editable => needsStop true false false
 end.
Record Display := display { sourceState : History; visibleUnits : Text;
                            anchorAt : nat; caretAt : nat; dirty : bool }.
Definition reveal s v p := display (sourceState s) v p p (dirty s).
Definition frameStop s last :=
 let limit := length (visibleUnits s) in
 if canLand last limit then reveal s (visibleUnits s) (afterFrame last limit) else s.
Fixpoint walkFence (left:nat) (remaining:list Text) :=
 match remaining with
 | [] => left
 | x::xs => walkFence (left + S (length x)) xs
 end.
Definition codeStop s edge next :=
 let v:=visibleUnits s in
 reveal s (if createStop next then splice v edge 0 [LF] else v) (S edge).
Definition removeStop s at_ :=
 splice (visibleUnits s) at_ 1 [].
Definition atStop (value:Text) (point:nat) (h:History) :=
 push h (splice (now h) point 0 value).
"""
