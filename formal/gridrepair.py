"""Check the production E-row table projection. The parser and Qt report
the observed shape of each frame, not a promise they have the right shape.
The projection's shape and source guards are read from those observations.
"""
if __package__:
    from .frames import init, expect, early, returned, arrow
    from .viewport import checked, expr, strip, unique, lower
else:
    from frames import init, expect, early, returned, arrow
    from viewport import checked, expr, strip, unique, lower


def held_binding(steps):
    guard,work=steps[21]["inner"]
    expect(guard,("==",("this.index.tables.size",),("tables.size",)))
    loop=work["inner"][2]["inner"]
    expect(init(loop[0],"i"),"0")
    expect(loop[-3],("<","i",("tables.size",)))
    expect(loop[-2],("++","i"))
    table,grid,branch,binding=loop[-1]["inner"]
    expect(init(table,"t"),("tables.at","i"))
    expect(init(grid,"grid"),("operator[]","this.index.tables","i"))
    checked("&" in grid["inner"][0]["type"]["qualType"],"persist the visible prefix in the index")
    expect(branch["inner"][0],("&&",("==","grid.columns",("t.columns",)),(">","grid.rows",("t.rows",))))
    locate,start,scan,finish=branch["inner"][1]["inner"]
    expect(init(locate,"pending"),((("doc.findBlock",("+",("t.lastPosition",),"1")),"next"),))
    expect(init(start,"n"),("+",("t.rows",),"1"))
    expect(scan["inner"][0],("&&",("<=","n","grid.rows"),("sourceLine","pending")))
    a,b,stop,peer,increment=scan["inner"][1]["inner"]
    p=("+","grid.first","n")
    expect(init(a,"first"),("this.index.starts.at",p))
    expect(init(b,"end"),("-",("this.index.starts.at",("+",p,"1")),"1"))
    expect(stop["inner"][0],("operator!=",((("construct","QStringView","source"),"sliced"),
                                      "first",("-","end","first")),("pending.text",)))
    checked(stop["inner"][1]["kind"]=="BreakStmt","different row ends comparison")
    expect(peer,("operator=","pending",("pending.next",)))
    expect(increment,("++","n"))
    expect(finish["inner"][0],(">","n","grid.rows"))
    expect(finish["inner"][1],("=","grid.rows",("t.rows",)))
    expect(binding["inner"][0],("&&",("==",("t.rows",),"grid.rows"),("==",("t.columns",),"grid.columns")))
    expect(binding["inner"][1]["inner"][1],("this.frames.insert",("-",("t.firstPosition",),"1"),"i"))
    second=steps[22]["inner"][1]["inner"][1]["inner"][-1]["inner"]
    expect(second[-2],("=","x",("this.index.starts.at",("+",("+","grid.first","grid.rows"),"1"))))


def literal_row(m):
    test,dispatch,_=m["describeBodyInput"][16]["inner"][1]["inner"][2]["inner"]
    expect(test,("literalTableRow","first"))
    expect(unique(dispatch["inner"]),("operator=","writing",("this.writeLiteralRow",("operator*","gap"),("*","grid"),"cell")))
    base,row,valid,start,stop,bounds,offset,result=m["writeLiteralRow"]
    expect(init(base,"base"),"this.bodyBaseline.visible")
    expect(init(row,"owner"),("this.bodyOwners.physicalRow",("base.original",("-",("grid.firstPosition",),"1")),"grid",("cell.row",)))
    expect(valid["inner"][0],("||",("||",("!",("owner.operator bool",)),("!=",("cell.column",),"0")),
                               ("!=",("cell.columnSpan",),("grid.columns",))))
    expect(init(start,"begin"),("+",("base.original",("-",("cell.firstPosition",),"1")),"1"))
    expect(init(stop,"end"),("base.original",("cell.lastPosition",)))
    left,right=arrow("owner","first"),arrow("owner","last")
    section=lambda s,a,z:((("construct","QStringView",s),"sliced"),a,("-",z,a))
    expect(bounds["inner"][0],("||",("||",("||",("||",("<=","begin","0"),(">","begin","g.before")),
        (">",("+","g.before","g.removed"),"end")),(">","end",("base.text.size",))),
        ("operator!=",section("this.markdown",left,right),section("base.text","begin","end"))))
    for check in (valid,bounds):
        returned(check["inner"][1],("defaultValue","std::optional<Written>"))
    expect(init(offset,"at"),("+",left,("-","g.before","begin")))
    returned(result,("construct","Written",("fields","g.before","g.removed","g.length","at",
        ("+","at","g.removed"),("captureUnits",("grid.document",),"g.start","g.length"),*("fieldDefault",)*4,("defaultValue","std::shared_ptr<const Boundary>"))))
    cell,at,edge,frame,raw,end,guard,attach,local,read,check,frames,shape,install=m["restoreLiteralRow"]
    expect(init(cell,"cell"),("grid.cellAt",("first.position",)))
    expect(init(at,"at"),("-",("grid.firstPosition",),"1"))
    expect(init(edge,"edge"),("this.bodyBaseline.visible.original","at"))
    expect(init(frame,"frame"),("this.bodyOwners.frame","edge","grid"))
    expect(init(raw,"raw"),("this.bodyOwners.physicalRow","edge","grid",("cell.row",)))
    expect(init(end,"end"),("this.bodyOwners.frameEnd","edge","grid"))
    a,z=arrow("raw","first"),arrow("raw","last")
    checked(early(guard,None)==("||",("||",("||",("!",("frame.operator bool",)),("!",("raw.operator bool",))),
       ("<","end",z)),("operator!=","first",((("cell.lastCursorPosition",),"block"),))),"the entire bound row")
    expect(init(attach,"attachment"),(("attached","this.markdown",arrow("frame","start")),"first"))
    expect(init(local,"local"),("operator+",("operator+",("this.markdown.mid","attachment",("-",a,"attachment")),
            ("first.text",)),("this.markdown.mid",z,("-","end",z))))
    expect(init(read,"parsed"),("this.readRepair","first","local",False))
    checked(early(check,None)==("!",("parsed.operator bool",)),"no unparsed install")
    expect(init(frames,"frames"),("tables",("parsed.get",)))
    first=("frames.first",)
    slot=((first,"cellAt"),("cell.row",),"0")
    checked(early(shape,None)==("||",("||",("||",("!=",("frames.size",),"1"),
          ("!=",((first,"rows"),),("grid.rows",))),("!=",((first,"columns"),),("grid.columns",))),
          ("literalTableRow",((((slot,"firstCursorPosition"),),"block"),))),"repaired row in same grid")
    expect(install,("this.installTableRows","first",((("grid.document",),"findBlock"),
                   ("+",("grid.lastPosition",),"1")),"at","attachment","local","parsed"))


def frame_grant(m):
    # Check on the old runs, before publication. An estimate from the
    # next visible character cannot own the first pipe or the stylesheet.
    gate,limit=m["documentCursorMap"][-2]["inner"]
    expect(gate,("&&",("this.bodyBasis.operator bool",),
                ("sameSnapshot",(arrow("this.bodyBasis","text"),),"this.markdown")))
    structural,limit=limit["inner"]
    expect(structural,("this.bodyOwners.constrainSeparators","this.markdown","this.bodyBaseline.visible.runs","out"))
    expect(limit,("this.bodyOwners.constrainFrameStarts","this.markdown","this.bodyBaseline.visible.runs","out"))
    returned(m["documentCursorMap"][-1],"out")
    skip,stops,loop=m["constrainFrameStarts"]
    checked(early(skip,None)==("this.frames.isEmpty",),"only a bound frame has a structural boundary")
    checked([(v["name"],expr(unique(v["inner"]))) for v in stops["inner"]]==
            [("oldStop","0"),("newStop","0")],"two origins")
    expect(loop["inner"][1]["inner"][0]["inner"][-1],"runs")
    edge,check,old,new=loop["inner"][-1]["inner"]
    expect(init(edge,"edge"),"run.original")
    guard,scope=check["inner"]
    expect(guard,("&&",("&&",("||",("!=","edge","oldStop"),("!=","run.start","newStop")),
                               (">=","edge","0")),("<","edge",("map.sourceStart.size",))))
    lookup,accept=scope["inner"]
    expect(init(lookup,"ordinal"),("this.frames.value","edge",("-","1")))
    expect(accept["inner"][0],(">=","ordinal","0"))
    first,css,assign=accept["inner"][1]["inner"]
    expect(init(first,"first"),("this.index.starts.at",(("this.index.tables.at","ordinal"),"first")))
    expect(init(css,"limit"),(("attached","source","first"),"first"))
    expect(assign,("=",("operator[]","map.sourceStart","edge"),("if",("<",("map.sourceStart.at","edge"),"0"),"limit",("qMin",("map.sourceStart.at","edge"),"limit"))))
    expect(old,("=","oldStop",("+","edge","run.length")))
    expect(new,("=","newStop",("+","run.start","run.length")))


def grid_program(m):
    frame_grant(m)
    held_binding(m["bind"])
    t=m["restoreTableRows"]
    returned(t[-1],("this.installTableRows","first","last","at","attachment","local","parsed"))
    install=m["installTableRows"]
    expect(init(install[0],"doc"),("this.page.document",))
    t=t[:-1]+install[1:]
    literal_row(m)
    checked(len(t)==58,"table projection sequence")
    def var(n,name,value):
        expect(init(t[n],name),value)
    def reject(n,test):
        checked(early(t[n],False)==test,("table rejection gate",n))
    var(0,"doc",("this.page.document",))
    pipe=lambda row: (( (row+".text",),"contains"),"124","default")
    reject(1,("||",("!",pipe("first")),("!",pipe("last"))))
    var(2,"base","this.bodyBaseline.visible")
    pred=("-",("first.position",),"1")
    var(3,"original",("if",("first.position",),("+",("base.original",pred),"1"),"0"))
    var(4,"owner",("this.bodyOwners.lineAt","original"))
    reject(5,("||",("||",("!",("owner.operator bool",)),("!=",(arrow("owner","body"),"first"),"original")),
                    arrow("owner","fence")))
    var(6,"raw",(arrow("owner","raw"),"first"))
    var(7,"header","raw")
    var(8,"at",("if",("first.position",),pred,"0"))
    var(9,"previous",("first.previous",))
    peer=("previous.previous",)
    var(10,"table",("if",("&&",("&&",("previous.isValid",),("==",("previous.length",),"1")),((peer,"isValid"),)),
                         ((("construct","QTextCursor",peer),"currentTable"),),"nullptr"))
    gate,branch=t[11]["inner"]
    join=lower(expr(gate),{"table":"hasFrame",("==",("+",("table.lastPosition",),"1"),("previous.position",)):"touch",
                    (">=","raw","2"):"(Nat.leb 2 raw)",("operator!=",("this.markdown.at",("-","raw","2")),"10"):"(negb (Nat.eqb before LF))"})
    edge,grid,test,header,at=branch["inner"]
    expect(init(edge,"edge"),("-",("table.firstPosition",),"1"))
    expect(init(grid,"grid"),("this.bodyOwners.frame",("base.original","edge"),("*","table")))
    checked(early(test,False)==("||",("!",("grid.operator bool",)),(">=",arrow("grid","start"),"raw")),"grid owner")
    expect(header,("=","header",arrow("grid","start")))
    expect(at,("=","at","edge"))
    end=("-",("+",("last.position",),("last.length",)),"1")
    var(12,"source",("captureUnits","doc",("first.position",),("-",end,("first.position",))))
    var(13,"rows",("operator+",("this.markdown.mid","header",("-","raw","header")),"source"))
    var(14,"groups",("tableRows","rows"))
    rows=(("groups.first",),"rows")
    sourceBad=lower(early(t[15],False),{
      ("!=",("groups.size",),"1"):"(negb (Nat.eqb groups 1))",
      ("!=", (("groups.first",),"first"),"0"):"(negb (Nat.eqb first 0))",
      ("!=",rows,("rows.count","10","default")):"(negb (Nat.eqb rows feeds))"})
    var(16,"attachment",(("attached","this.markdown","header"),"first"))
    expect(t[17]["inner"][0],("&&",("&&",("&&",("==","header","raw"),("<","attachment","header")),
                                          ("==",("previous.length",),"1")),(">","at","0")))
    expect(t[17]["inner"][1],("--","at"))
    var(18,"local",("operator+",("this.markdown.mid","attachment",("-","header","attachment")),"rows"))
    var(19,"parsed",("this.readRepair","first","local",False))
    reject(20,("!",("parsed.operator bool",)))
    var(21,"frames",("tables",("parsed.get",)))
    frameBad=lower(early(t[22],False),{
      ("!=",("frames.size",),"1"):"(negb (Nat.eqb frames 1))",
      ("!=",((("frames.first",),"rows"),),rows):"(negb (Nat.eqb actualRows rows))",
      ("!=",((("frames.first",),"columns"),),(("groups.first",),"columns")):"(negb (Nat.eqb actualColumns columns))"})
    var(23,"following",("last.next",))
    consume=lower(expr(t[24]["inner"][0]),{("following.isValid",):"valid",("==",("following.length",),"1"):"empty",
        ("bodyLine","following"):"body",((("construct","QTextCursor","following"),"currentTable"),):"nested",
        ("sourceLine","following"):"literal"})
    expect(t[24]["inner"][1],("operator=","last","following"))
    var(25,"stop",end)
    var(26,"anchor",("doc.findBlock","at"))
    checked([(x["name"],expr(x["inner"][0])) for x in t[27]["inner"]]==[("start",("anchor.blockNumber",)),
                  ("count",("+",("-",("last.blockNumber",),"start"),"1"))],"history span")
    expect(t[28]["inner"][0],"this.page.history.preservePrevious")
    returned(unique(strip(t[28]["inner"][1])["inner"][-1]["inner"]),("this.freezeWrittenBody","runs"))
    expect(t[29],("this.flushContent",False))
    stale=lower(early(t[30],False),{("this.inSource",):"sourceView",("!=","doc",("this.page.document",)):"changed",
        ("first.isValid",):"validFirst",("last.isValid",):"validLast",("!=",("first.document",),"doc"):"foreign",
        ("!=",end,"stop"):"moved",("operator!=",((("construct","QStringView","this.markdown"),"mid"),"attachment",
        ("local.size",)),"local"):"different"})
    for i,name,subject in ((31,"guard","this.loading"),(32,"automatic","this.page.history.automatic")):
        checked([expr(x) for x in init(t[i],name)["inner"]]==[subject,True],"suppress nested edit")
    var(33,"keep",("keepTextView","this.page"))
    blocks=(arrow("parsed","blockCount"),)
    expect(t[34],("this.page.history.foldProjection","start","count",blocks,False))
    var(35,"c","doc")
    expect(t[36],("c.setPosition","at","default"))
    expect(t[37],("c.setPosition","stop","KeepAnchor"))
    var(38,"keepAnchor",("!",("sourceLine","anchor")))
    var(39,"oldFormat",("anchor.blockFormat",))
    var(40,"oldMarker",((("construct","QTextCursor","anchor"),"blockCharFormat"),))
    expect(t[41],("c.beginEditBlock",))
    expect(t[42],("c.removeSelectedText",))
    expect(t[43],("c.setBlockFormat",("if","keepAnchor","oldFormat",("standardParagraphFormat","doc"))))
    expect(t[44],("c.setBlockCharFormat",("if","keepAnchor","oldMarker",("rect",))))
    expect(t[45],("installContents","c",("operator*","parsed"),"keepAnchor"))
    expect(t[46],("c.endEditBlock",))
    var(47,"visible","this.bodyBaseline.visible.text")
    var(48,"value",("captureUnits",("parsed.get",),"BodyIndex"))
    expect(t[49],("visible.replace","at",("-","stop","at"),"value"))
    expect(t[50],("this.page.codeScroll.fences.change","doc","at",("value.size",)))
    expect(t[51],("this.page.updateCodeGutter",))
    expect(t[52],("operator()","this.page.afterPaste",("fields","start",("+","start",blocks))))
    expect(t[53],("this.page.reflowLayout",))
    expect(t[54],("this.draft.invalidate",))
    expect(t[55],("this.deferBodyExport","visible","default","default"))
    expect(t[56],("this.updateContext",))
    returned(t[57],True)
    return f"""
Definition frameLimit (estimate attachment:nat) := Nat.min estimate attachment.
Definition frameAnchor (estimate:option nat) attachment :=
 match estimate with None=>attachment | Some p=>frameLimit p attachment end.
Definition gridJoin (hasFrame touch:bool) (raw before:nat) := {join}.
Definition gridCandidate (s:Text) (header raw:nat) (live:Text) :=
  selected s header (raw-header) ++ live.
Definition gridScan (s:Text) (attach header raw:nat) (live:Text) :=
  selected s attach (header-attach) ++ gridCandidate s header raw live.
Definition gridReady (groups first rows feeds frames actualRows columns actualColumns:nat) :=
  negb (orb {sourceBad} {frameBad}).
Definition gridSeam (valid empty body nested literal:bool) := {consume}.
Definition gridStale (sourceView changed validFirst validLast foreign moved different:bool) := {stale}.
Definition gridMirror (body:Text) (start stop:nat) (value:Text) :=
  splice body start (stop-start) value.
Definition gridEffects :=
  Parse::Flush::Fold::Replace::Index::Gutter::Layout::Invalidate::Bind::Context::[].
Definition gridLeave (e:Event) (literal ready stale:bool) :=
  match admission e with
  | Install=>if andb (andb literal (negb (cell e))) ready
             then if stale then Stale else Install else Stay
  | other=>other end.
Fixpoint gridSame (a b:Text) : bool :=
  match a,b with
  | [],[]=>true
  | x::xs,y::ys=>andb (Nat.eqb x y) (gridSame xs ys)
  | _,_=>false end.
Fixpoint gridPending (raw:list Text) (shown:list (bool*Text)) : bool :=
  match raw,shown with
  | [],_=>true
  | x::xs,(e,y)::ys=>andb (andb e (gridSame x y)) (gridPending xs ys)
  | _,_=>false end.
Definition gridBound actual (extra:list Text) shown :=
  if gridPending extra shown then actual else actual + length extra.
"""
