"""Lower source/body navigation. Neither the lexical projection nor a
proposed text diff supplies source grants. The verified paragraph and
cell intervals delimit each call to the column transform.
"""
if __package__:
    from .frames import methods, init, expect, returned, early, arrow
    from .viewport import expr, strip, unique, checked, walk
else:
    from frames import methods, init, expect, returned, early, arrow
    from viewport import expr, strip, unique, checked, walk


def extract_switch_mapping(translate_header, path):
    m=methods("editor/switchmapping.h","Logical::SwitchMapping",dict(project=3,column=5))
    m.update(methods("editor/bodyowners.h","Logical::BodyOwners",dict(lineAt=1,sourceLineAt=1)))
    m.update(methods("editor/draftlines.h","Logical::DraftLines",dict(blankPoint=2,caret=4)))
    m.update(methods("editor/draftlines.h","Logical::DraftLines::Side",dict(following=1,gap=2)))
    m.update(methods("editor/viewpoint.h","Rendering::Viewpoint",dict(focusVisible=1,alignReadingColumn=2)))
    m.update(methods("editor/editor.h","Editor",dict(Editor=0,pairedPoint=2,pairedLinePoint=2,
                                                       pairedCellPoint=3,hasNavigationPair=0)))
    m.update(methods("editor/editor.h","Editor::Navigation",dict(alignParagraphs=0)))
    m.update(methods("editor/editor.h","Editor::SwitchPositions",dict(matches=3)))
    def uses(n,name):
        return any(x.get("name")==name for x in walk(n))
    action=unique(n for n in m.pop("Editor") if uses(n,"pairedPoint"))
    m["switch"]=unique(n for n in walk(action) if n.get("kind")=="LambdaExpr" and
                       uses(n,"pairedPoint") and uses(n,"setCurrentWidget"))["inner"][-1]["inner"]
    action=m["switch"]
    expect(init(action[0],"replacing"),"this.loading")
    check,body=action[1]["inner"]
    expect(check,("!","replacing"))
    raw,write,read=unique(body["inner"])["inner"]
    expect(raw,"raw")
    expect(write,("this.page.settlePreedit",))
    expect(read,("this.source.settlePreedit",))
    # All observations below are made after the old owner has settled.
    m["switch"]=[action[0],*action[2:]]
    return translate_header(path,"SwitchKernel")+lower(m)


def columns(m):
    same,diff,begin,verify,miss,last=m["project"]
    checked(early(same,"pos")==("operator==","from","to"),"literal column")
    expect(init(diff,"changes"),("changes","from","to"))
    checked([(d["name"],expr(d["inner"][0])) for d in begin["inner"]]==
            [("result",("-","1")),("x","0"),("y","0")],"both frontiers start at zero")
    visit,a,b,ds,callback=init(verify,"valid")["inner"]
    checked(list(map(expr,(visit,a,b,ds)))==["visitChanges","from","to","changes"],"validate the entire proposal")
    decide,x,y,accept=strip(callback)["inner"][-1]["inner"]
    expect(decide["inner"][0],("<","result","0"))
    test,keep,changed=unique(decide["inner"][1]["inner"])["inner"]
    expect(test,("<","pos","c.before"))
    advance=("+","y",("-","pos","x"))
    expect(keep,("=","result",advance))
    end=("+","c.before","c.removed")
    expect(changed["inner"][0],("<","pos",end))
    expect(changed["inner"][1],("=","result",("+","c.after",
           ("construct","int",("bound",("-","pos","c.before"),"c.added")))))
    expect(x,("=","x",end))
    expect(y,("=","y",("+","c.after","c.added")))
    returned(accept,True)
    checked(early(miss,("-","1"))==("!","valid"),"no partial mapping")
    returned(last,("if",("<","result","0"),advance,"result"))
    guard,plain,line,forward,reverse,miss,lookup,result=m["column"]
    checked(early(guard,("-","1"))==("||",("||",("||",("<","offset","0"),("<","rawLength","0")),
           ("!=",("map.sourceStart.size",),("map.plain.size",))),
           (">","offset",("if","raw","rawLength",("body.size",)))),"one source start per projected unit")
    expect(init(plain,"plain"),"map.plain")
    expect(line["inner"][0],("plain.contains","10","default"))
    first,_,stop,inc,replace=unique(line["inner"][1]["inner"])["inner"]
    expect(init(first,"i"),"0")
    expect(stop,("<","i",("plain.size",)))
    expect(inc,("++","i"))
    expect(replace["inner"][0],("&&",("operator==",("plain.at","i"),"10"),("||",
           (">=","i",("body.size",)),("operator!=",("operator[]","body","i"),"10"))))
    expect(replace["inner"][1],("operator=",("operator[]","plain","i"),("if",("&&",
           ("<","i",("body.size",)),("operator==",("operator[]","body","i"),"LineSeparator")),
           "LineSeparator","Space")))
    expect(forward["inner"][0],"raw")
    first,pos,out=forward["inner"][1]["inner"]
    expect(init(first,"first"),("map.sourceStart.cbegin",))
    expect(init(pos,"pos"),("lower_bound","first",("map.sourceStart.cend",),"offset"))
    returned(out,("project","plain","body",("construct","int",("operator-","pos","first"))))
    expect(init(reverse,"pos"),("project","body","plain","offset"))
    checked(early(miss,("-","1"))==("<","pos","0"),"unverified mapping")
    expect(init(lookup,"mapped"),("map.sourceStart.value","pos","rawLength"))
    returned(result,("if",("&&",(">=","mapped","0"),("<=","mapped","rawLength")),"mapped",("-","1")))


def rows(m):
    none=("defaultValue","std::optional<Line>")
    for name,side in (("sourceLineAt","raw"),("lineAt","body")):
        *negative,find,gate,found=m[name]
        if side=="raw":
            checked(early(unique(negative),none)==("<","raw","0"),"nonnegative source position")
        call,first,end,pos,order=init(find,"it")["inner"]
        checked(list(map(expr,(call,first,end,pos)))==["lower_bound",("this.lines.cbegin",),
               ("this.lines.cend",),side],"one ordered occurrence index")
        returned(unique(strip(order)["inner"][-1]["inner"]),("<","line."+side+".last","pos"))
        begin=(arrow("it",side),"first")
        stop=(arrow("it",side),"last")
        absent=("operator==","it",("this.lines.cend",))
        missing=("||",absent,("<",side,begin)) if side=="body" else (
            "||",("||",("||",absent,("<",begin,"0")),("<",stop,"0")),("!",("contains",begin,stop,side)))
        checked(early(gate,none)==missing,"reject unowned gap")
        returned(found,("operator*","it"))
    source=("this.source.document",)
    body=("this.page.document",)
    def extent(doc): return ("-",((doc,"characterCount"),),"1")
    returned(unique(m["hasNavigationPair"]),("&&",("this.bodyBasis.operator bool",),
        ("snapshot","this.contentDirty","this.projectedDraft",("||","this.sourceMatchesSnapshot",
        ("sameSnapshot","this.sourceEdits.text","this.markdown")),
        ("sameSnapshot",(arrow("this.bodyBasis","text"),),"this.markdown"),
        ("==",("this.bodyBaseline.visible.text.size",),extent(body)),("==",("this.markdown.size",),extent(source)))))
    line=m["pairedLinePoint"]
    checked(early(line[1],("-","1"))==("!",("this.hasNavigationPair",)),"snapshot")
    expect(init(line[2],"line"),("if","raw",("this.bodyOwners.sourceLineAt",("from.position",)),
        ("this.bodyOwners.lineAt",("from.position",))))
    checked([expr(x["inner"][0]) for x in line[4]["inner"]]==[arrow("line","raw"),arrow("line","body")],
            "paired intervals")
    unsafe=("<","a.first","0")
    for cond in [("<","b.first","0"),("<","a.last","a.first"),("<","b.last","b.first"),
                 (">","a.last",("this.markdown.size",)),(">","b.last",("visible.size",))]:
        unsafe=("||",unsafe,cond)
    checked(early(line[5],("-","1"))==unsafe,"two bounded occurrences")
    for read,name,field,root in [(line[6],"src","a","this.markdown"),(line[7],"rich","b","visible")]:
        expect(init(read,name),((("construct","QStringView",root),"sliced"),field+".first",
                                ("-",field+".last",field+".first")))
    expect(init(line[8],"at"),("-",("from.position",),("if","raw","a.first","b.first")))
    expect(init(line[9],"base"),("if","raw","b.first","a.first"))
    checked(early(line[10],("+","base","at"))==("operator==","src","rich"),"unaltered literal row")
    expect(init(line[13],"peer"),("column","raw","at",("-","a.last","a.first"),"map","rich"))
    returned(line[14],("if",("<","peer","0"),("-","1"),("+","base","peer")))
    cells=m["pairedCellPoint"]
    expect(init(cells[9],"line"),("if","raw",("from.block",),((source,"findBlockByNumber"),
           ("+",("+","header","row"),("construct","int",(">","row","0"))))))
    expect(init(cells[11],"text"),("line.text",))
    expect(init(cells[12],"cells"),("tableCells","text",("table.columns",)))
    expect(init(cells[16],"owner"),("table.cellAt","row","column"))
    checked(early(cells[18],("owner.firstPosition",))==("&&","raw",("==",("from.blockNumber",),("+","header","1"))),
            "divider uses its own field boundaries")
    expect(init(cells[24],"body"),("captureUnits",body,"bodyStart",("-",("owner.lastPosition",),"bodyStart")))
    expect(init(cells[26],"peer"),("column","raw","local",("-","end","start"),"map","body"))
    returned(cells[27],("if",("<","peer","0"),("-","1"),("+",("if","raw","bodyStart","rawStart"),"peer")))
    following=m["following"]
    expect(init(following[0],"prior"),(("query","this.tree","0","row"),"occupied"))
    bound,predicate=strip(unique(following[1]["inner"]))["inner"]
    expect(bound,"this.lowerBound")
    returned(unique(strip(predicate)["inner"][-1]["inner"]),(">","w.occupied","prior"))
    prefix,find,value=m["gap"]
    expect(init(prefix,"n"),("+",(("query","this.tree","0","edge"),"occupied"),("construct","int",("!","before"))))
    use,query,empty=init(find,"other")["inner"]
    expect(use,"n")
    expect(empty,("-","1"))
    fn,cond=strip(query)["inner"]
    expect(fn,"this.lowerBound")
    returned(unique(strip(cond)["inner"][-1]["inner"]),(">=","w.occupied","n"))
    expect(strip(unique(value["inner"]))["inner"][1],("-",("-","edge","other"),"1"))
    gaps=m["blankPoint"]
    expect(init(gaps[4],"next"),("from.following","row"))
    expect(init(gaps[7],"distance"),("-",("if",("<","next","0"),("from.size",),"next"),"row"))
    expect(init(gaps[8],"available"),("to.gap","stop",True))
    expect(init(gaps[9],"peer"),("construct","int",("blank","stop","available","distance")))
    expect(init(gaps[11],"block"),((arrow("to.doc","findBlockByNumber")),"peer"))
    returned(gaps[12],("if",("block.isValid",),("block.position",),("-","1")))


def live(m):
    same,compare,*_=m["alignParagraphs"]
    returned(unique(init(same,"sameUnit")["inner"][-1]["inner"]),("translated",("operator==","body","plain"),
        ("operator==","plain","10"),("||",("operator==","body","32"),("operator==","body","LineSeparator"))))
    expect(compare["inner"][0],("==",("this.bodyText.size",),("this.map.plain.size",)))
    expect(compare["inner"][1]["inner"][0],("=","this.aligned",("equal",("this.bodyText.cbegin",),
           ("this.bodyText.cend",),("this.map.plain.cbegin",),"sameUnit")))
    c=m["caret"]
    expect(init(c[1],"to"),("this.side",("!","raw")))
    expect(init(c[3],"rank"),("this.partner","raw",("cursor.blockNumber",)))
    checked(early(c[4],("-","1"))==("<","rank","0"),"no draft peer")
    expect(init(c[5],"peer"),(arrow("to.doc","findBlockByNumber"),"rank"))
    expect(init(c[6],"line"),("if","raw",(arrow("this.source.doc","findBlockByNumber"),
           ("this.partner",False,"rank")),"peer"))
    checked(early(c[7],("-","1"))==("||",("!",("peer.isValid",)),("!",("line.isValid",))),"read two live rows")
    expect(init(c[8],"md"),("line.text",))
    first,_,more,step,append=c[9]["inner"]
    expect(init(first,"b"),("line.next",))
    expect(more,("&&",("b.isValid",),("==",("this.source.kind",("b.blockNumber",)),"Continuation")))
    expect(step,("operator=","b",("b.next",)))
    expect(append,("operator+=","md",("operator+","10",("b.text",))))
    expect(init(c[10],"rich"),("if","raw","peer",("cursor.block",)))
    expect(init(c[11],"visible"),("rich.text",))
    expect(init(c[12],"map"),("rowMap","rich","md","mapLine"))
    expect(c[13]["inner"][0],("==","use","Projection"))
    convert,literal=c[13]["inner"][1]["inner"]
    expect(convert,("map.plain.replace","10","32"))
    checked(early(literal,("-","1"))==("operator!=","map.plain","visible"),"projection keeps the literal gate")
    expect(init(c[14],"p"),("if","raw",("-",("cursor.position",),("line.position",)),("cursor.positionInBlock",)))
    expect(init(c[15],"offset"),("column","raw","p",("construct","int",("md.size",)),"map","visible"))
    returned(c[16],("if",("<","offset","0"),("-","1"),("+",("peer.position",),"offset")))


def switch(m):
    paired,typed,cell,kept,line,matched,empty,section=m["pairedPoint"]
    expect(init(paired,"paired"),("&&",("this.draft.current",("this.page.document",),("this.source.document",)),
           ("!",("this.draft.changed",))))
    expect(typed["inner"][0],"paired")
    lookup,guard=typed["inner"][1]["inner"]
    command,kind,cursor,_,purpose=init(lookup,"at")["inner"]
    checked(list(map(expr,(command,kind,cursor,purpose)))==["this.draft.caret","raw","from","Navigation"],
            "only live navigation can use a nonliteral column")
    checked(early(guard,"at")==(">=","at","0"),"live row first")
    expect(init(cell,"cell"),("this.pairedCellPoint","raw","from","paired"))
    checked(early(kept,"cell")==(">=","cell","0"),"cell before prose")
    expect(init(line,"line"),("this.pairedLinePoint","raw","from"))
    checked(early(matched,"line")==(">=","line","0"),"bound line before context search")
    expect(empty["inner"][0],"paired")
    lookup,guard=empty["inner"][1]["inner"]
    expect(init(lookup,"gap"),("this.draft.blankPoint","raw","from"))
    checked(early(guard,"gap")==(">=","gap","0"),"live blank rank")
    returned(section,("this.pairedSectionPoint","raw","from"))
    action=m["switch"]
    before=arrow("previous","before")
    after=arrow("previous","after")
    source=("this.source.document",)
    body=("this.page.document",)
    returned(unique(m["matches"]),("returning",("==","this.before.raw","raw"),
             ("operator==","this.body","rich"),("operator==","this.source","plain"),
             ("==","this.bodyRevision",("rich.revision",)),("==","this.sourceRevision",("plain.revision",))))
    expect(init(action[20],"start"),("atOrigin",("!","saved.top"),("!","saved.left")))
    block=action[21]["inner"][1]["inner"]
    expect(init(block[5],"origin"),("if","raw",body,source))
    expect(init(block[6],"target"),("if","raw",source,body))
    expect(init(block[7],"last"),("-",("target.characterCount",),"1"))
    pos,_,set_,match,exact,stale,nav,_,fallback=init(block[8],"map")["inner"][-1]["inner"]
    checked(early(pos,("-","1"))==("||",("<","pos","0"),(">=","pos",("origin.characterCount",))),"origin range")
    expect(set_,("from.setPosition","pos","default"))
    expect(init(match,"paired"),("this.pairedPoint",("!","raw"),"from"))
    checked(early(exact,("qMin","last","paired"))==(">=","paired","0"),"bound occurrence before context")
    checked(early(stale,("-","1"))==(">=","projected","0"),"never use committed text for a live draft")
    expect(init(nav,"nav"),("this.navigationFor","sourceText"))
    returned(fallback,("qBound","0","mapped","last"))
    expect(init(block[9],"returning"),("&&",("previous.operator bool",),(arrow("previous","matches"),"raw",body,source)))
    expect(init(block[10],"sameCursor"),("&&","returning",("saved.sameCursor",after)))
    expect(init(block[11],"focus"),("if","sameCursor",(before,"position"),("if",(">=","projected","0"),
           "projected",("operator()","map","saved.position"))))
    expect(init(block[12],"anchor"),("if","sameCursor",(before,"anchor"),
           ("if",("==","saved.anchor","saved.position"),"focus",("operator()","map","saved.anchor"))))
    expect(block[14],("=","focus",("qBound","0","focus","last")))
    expect(block[15],("=","anchor",("if",("<","anchor","0"),"focus",("qMin","last","anchor"))))
    expect(block[16]["inner"][0],("flipped",("<","saved.anchor","saved.position"),
           ("<","saved.position","saved.anchor"),"anchor","focus"))
    expect(block[16]["inner"][1],("qSwap","anchor","focus"))
    expect(block[18],("cursor.setPosition","anchor","default"))
    expect(block[19],("cursor.setPosition","focus","KeepAnchor"))
    expect(init(block[20],"sameLine"),("&&",("previous.operator bool",),("reuseEdge","returning",
           *[("==","saved."+key,(after,key)) for key in ("first","top","left","y")])))
    expect(init(block[22],"edge"),("if","sameLine",(before,"first"),("if","start","0",
           ("if",("==","saved.first","saved.position"),"focus",("operator()","map","saved.first")))))
    expect(block[23]["inner"][0],("&&",(">=","edge","0"),("<=","edge","last")))
    expect(block[23]["inner"][1]["inner"][1],("reading.setPosition","edge","default"))
    expect(action[36]["inner"][0],("&&",("!","replacing"),("||","followFocus",("reading.isNull",))))
    expect(action[37]["inner"][1],("operator=","this.lastSwitch",("construct","SwitchPositions",
           ("fields",body,source,((body,"revision"),),((source,"revision"),),"saved",("this.viewPosition",)))))


def position(m):
    _,edge,guard,normalize,result=m["focusVisible"]
    expect(init(edge,"edge"),("view.cursorRect",))
    checked(early(guard,False)==("<=",("edge.height",),"0"),"real line height")
    expect(normalize,("edge.setWidth",("qMax","1",("edge.width",))))
    returned(result,((((("view.viewport",),"rect"),),"intersects"),"edge"))
    gate,edge,visible,column,wanted,write=m["alignReadingColumn"]
    checked(early(gate,None)==("||",("||",("!",("this.followsGlyphX",)),("target.isNull",)),
           ("!=",("target.document",),("this.document",))),"live unwrapped source")
    expect(init(edge,"edge"),("this.caret","target"))
    viewport=((("this.area",),"viewport"),)
    checked(early(visible,None)==("||",("||",("<=",("edge.height",),"0"),("<",("edge.bottom",),"0")),
                               (">=",("edge.top",),((viewport,"height"),))),"on-screen line")
    expect(init(column,"column"),("+",("construct","qint64",((("this.offset",),"x"),)),("edge.left",)))
    expect(init(wanted,"wanted"),("if",("<","column",((viewport,"width"),)),"0",("-","column","x")))
    bar=((("this.area",),"horizontalScrollBar"),)
    expect(write,("this.setHorizontalOffset",("construct","int",("qBound",("construct","qint64","0"),
           "wanted",("construct","qint64",((bar,"maximum"),))))))
    restore=m["switch"][35]["inner"][1]["inner"][-1]["inner"]
    expect(restore[0],("readingX.operator bool",))
    expect(restore[2]["inner"][0],"raw")
    expect(restore[2]["inner"][1],((("this.source.viewpoint",),"alignReadingColumn"),
           "reading",((("this.source.contentOrigin",),"x"),)))


def lower(m):
    columns(m)
    rows(m)
    live(m)
    switch(m)
    position(m)
    return program


program="""
From Corelib Require Import Lists.ListDef.
Require Import EditRender IndexedRows Pieces ColumnProgram.
(* Logical ranges include the caret just past the last printable unit.
   The two sides of a binder have distinct interval lengths. *)
Record Lane := lane { bodyStart:nat; bodyEnd:nat; rawStart:nat; rawEnd:nat }.
Definition first raw x := if raw:bool then rawStart x else bodyStart x.
Definition last raw x := if raw:bool then rawEnd x else bodyEnd x.
Fixpoint lookup raw p rows :=
 match rows with
 | nil=>None
 | h::t=>if Nat.ltb (last raw h) p then lookup raw p t
          else if contains (first raw h) (last raw h) p then Some h else None
 end.
Fixpoint offset (positions:list nat) p :=
 match positions with
 | nil=>0
 | h::t=>if Nat.ltb h p then S (offset t p) else 0
 end.
Fixpoint sourceAt (positions:list nat) i stop :=
 match positions,i with
 | nil,_=>stop
 | h::_,0=>h
 | _::t,S k=>sourceAt t k stop
 end.
(* The callback freezes the first answer while visitChanges still
   checks the remaining changes. A miss produces no position. *)
Fixpoint walk (ds:list Delta) x y p :=
 match ds with
 | nil=>y+(p-x)
 | None::_=>0
 | Some (a,b,n,k)::t=>
   if Nat.ltb p a then y+(p-x)
   else if Nat.ltb p (a+n) then b+bound (p-a) k
   else walk t (a+n) (b+k) p
 end.
Definition project old new ds p :=
 if sameText old new then Some p else
 match verify old new ds 0 0 with
 | Some _=>Some (walk ds 0 0 p)
 | None=>None
 end.
Definition column raw p stop markers plain rich ds :=
 if raw:bool then project plain rich ds (offset markers p)
 else match project rich plain ds p with
 | None=>None
 | Some i=>let x:=sourceAt markers i stop in if Nat.leb x stop then Some x else None
 end.
Definition ordered (a p x y:nat) :=
 if flipped (Nat.ltb a p) (Nat.ltb p a) x y then (y,x) else (x,y).

Definition softUnit c peer :=
 if Nat.eqb c 10 then match peer with
 | Some p=>if Nat.eqb p 10 then 10 else if Nat.eqb p 8232 then 8232 else 32
 | _=>32 end else c.
Fixpoint normalized (plain rich:Text) :=
 match plain with
 | []=>[]
 | c::t=>match rich with
         | []=>softUnit c None::normalized t []
         | p::ps=>softUnit c (Some p)::normalized t ps end
 end.
Definition local raw p stop markers plain rich ds :=
 column raw p stop markers (normalized plain rich) rich ds.
Definition choose (boundPoint:option nat) (projected:bool) fallback last :=
 match boundPoint with
 | Some n=>Some (bound n last)
 | None=>if projected then None else Some (bound fallback last)
 end.
Definition point (focus:bool) (p last:nat) (hint:option nat) :=
 match hint with | Some n=>bound n last | None=>if focus then 0 else bound p last end.
Definition orderedRange a p last (left right:option nat) :=
 let f:=point true p last right in
 let b:=point false f last left in ordered a p b f.
Definition reading (current sameFirst sameTrack samePan sameY top left:bool)
                   (saved first caret mapped prior:nat) :=
 if reuseEdge current sameFirst sameTrack samePan sameY then prior
 else if atOrigin top left then 0 else if Nat.eqb first saved then caret else mapped.
(* Once a real target row exists, no other occurrence can supply the
   column. Both ends are UTF-16 cursor positions, inclusive. *)
Definition mappedLane raw rows pos markers plain rich ds :=
 match lookup raw pos rows with
 | None=>None
 | Some r=>
   let n:=rawEnd r-rawStart r in
   let m:=bodyEnd r-bodyStart r in
   let delta:=pos-first raw r in
   if andb (Nat.leb (first (negb raw) r) (last (negb raw) r))
           (andb (Nat.eqb (length markers) (length plain)) (Nat.eqb (length rich) m)) then
     match local raw delta n markers plain rich ds with
     | None=>None
     | Some k=>Some (first (negb raw) r+k)
     end
   else None
 end.
Definition resolve typed cell line gap section :=
 match typed:option nat with Some n=>Some n|None=>
 match cell:option nat with Some n=>Some n|None=>
 match line:option nat with Some n=>Some n|None=>
 match gap:option nat with Some n=>Some n|None=>section end end end end.
(* A negative natural column is clamped to zero. A missing or stale
   measured row issues no horizontal positioning command. *)
Definition pan live visible width column margin maximum :=
 if andb live visible then
  Some (bound (if Nat.ltb column width then 0 else column-margin) maximum)
 else None.
"""
