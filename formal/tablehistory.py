"""Clang projection of table history. No expected fragment is passed in.

Coordinates in the model are observed after normalization of a Qt change.
Qt-local object indices are distinct from the stored logical properties.
"""
if __package__:
    from .frames import methods, init, expect, early, returned, arrow
    from .viewport import checked, lower, expr, strip, unique, walk, editor_declaration
else:
    from frames import methods, init, expect, early, returned, arrow
    from viewport import checked, lower, expr, strip, unique, walk, editor_declaration


def current(b,query="currentTable"):
    return ((("construct","QTextCursor",b),query),)


def target_program(grid):
    reject,find,read,finish=grid["resolve"]
    invalid=lower(early(reject,"nullptr"),{"document":"present",
        ("<","this.block","0"):"negative",
        (">=","this.block",("document.blockCount",)):"(Nat.leb (blockCount d) (rootRank k))"})
    expect(init(find,"first"),("document.findBlockByNumber","this.block"))
    expect(init(read,"table"),current("first"))
    op,test,yes,no=expr(unique(finish["inner"]))
    checked((op,yes,no)==("if","table","nullptr"),"target identity")
    good=lower(test,{"table":"true",
        ("==",("table.firstPosition",),("first.position",)):"(Nat.eqb (frameStart (shape t)) (firstPosition d))",
        ("==",("table.rows",),"this.rows"):"(Nat.eqb (rowCount (shape t)) (expectedRows k))",
        ("==",("table.columns",),"this.columns"):"(Nat.eqb (columnCount (shape t)) (expectedCols k))",
        ("<","this.row","this.rows"):"(rowInRange k)"})
    return f"""
Definition rowInRange k :=
 match targetRow k with None=>true|Some r=>Nat.ltb r (expectedRows k) end.
Definition rejectTarget k d (present negative:bool) := {invalid}.
Definition matchTable k d t := {good}.
Definition resolveTarget k d present negative :=
 if rejectTarget k d present negative then None else
 match atRank d with
 | Some t=>if matchTable k d t then Some t else None
 | None=>None end.
"""


def geometry_program(shape,ctor,state,history):
    target=unique(x for x in ctor["inner"] if x.get("anyInit",{}).get("name")=="target")
    expect(unique(target["inner"]),"where")
    branch,loop=shape["GridState"]
    expect(branch["inner"][0],("<","this.target.row","0"))
    store,done=branch["inner"][1]["inner"]
    expect(store,("operator=","this.format",("table.format",)))
    returned(done,None)
    zero,_,limit,increment,body=loop["inner"]
    expect(init(zero,"col"),"0")
    expect(limit,("<","col","this.target.columns"))
    expect(increment,("++","col"))
    read,selected=body["inner"]
    expect(init(read,"cell"),("table.cellAt","this.target.row","col"))
    guard,append=selected["inner"]
    pick=lower(expr(guard),{("==",("cell.column",),"col"):"(Nat.eqb (column c) j)",
                             ("==",("cell.rowSpan",),"1"):"(Nat.eqb (spanRows c) 1)"})
    add,pair=strip(append)["inner"]
    expect(add,"this.cells.append")
    checked([expr(x) for x in strip(pair)["inner"]]==["col",((("cell.format",),"toTableCellFormat"),)],
            "snapshot uses the owning column")
    first,make,result=state["shape"]
    checked(expr(init(first,"result"))[1:4]==("target.block","1","1") and
            expr(init(first,"result"))[7:9]==("anchor","pos"),"geometry scope and cursor")
    expect(make,("operator=","result.geometry",("make_shared","target","table")))
    returned(result,"result")

    resolve,_,missing,whole,cursor,begin,each,end=shape["restore"]
    expect(init(resolve,"table"),("this.target.resolve","document"))
    checked(early(missing,None)==("!","table"),"no write to a missing table")
    expect(whole["inner"][0],("<","this.target.row","0"))
    copy,index,install,done=whole["inner"][1]["inner"]
    expect(init(copy,"f"),"this.format")
    expect(index,("f.setObjectIndex",((("table.format",),"objectIndex"),)))
    expect(install,("table.setFormat","f"))
    returned(done,None)
    expect(init(cursor,"cursor"),("table.firstCursorPosition",))
    expect(begin,("cursor.beginEditBlock",))
    expect(end,("cursor.endEditBlock",))
    expect(each["inner"][1]["inner"][0]["inner"][-1],"this.cells")
    lookup,fmt,update=each["inner"][-1]["inner"]
    expect(init(lookup,"cell"),("table.cellAt","this.target.row","col"))
    expect(init(fmt,"f"),("restorePadding",((("cell.format",),"toTableCellFormat"),),"old"))
    owner,views,props,result=shape["restorePadding"]
    expect(owner,("old.setObjectIndex",("current.objectIndex",)))
    checked([(v["name"],expr(v["inner"][-1])) for v in views["inner"]]==[("base","current"),("prior","old")],
            "compare only the other properties")
    returned(result,("if",("operator==","base","prior"),"old","current"))
    keys=[x["referencedDecl"]["name"] for x in walk(props)
          if x.get("referencedDecl",{}).get("kind")=="EnumConstantDecl"]
    checked(keys==["TableCellTopPadding","TableCellBottomPadding"],"only vertical padding is owned")
    clearLive,clearPrior,switch=props["inner"][-1]["inner"]
    expect(clearLive,("base.clearProperty","prop"))
    expect(clearPrior,("prior.clearProperty","prop"))
    present,set_,clear=switch["inner"]
    expect(present,("old.hasProperty","prop"))
    expect(set_,("current.setProperty","prop",("old.property","prop")))
    expect(clear,("current.clearProperty","prop"))
    expect(update["inner"][0],("operator!=","f",("cell.format",)))
    expect(update["inner"][1],("cell.setFormat","f"))
    step=history["step"]
    prepare=unique(n for n in walk(step[16]) if n.get("kind")=="LambdaExpr")["inner"][-1]["inner"]
    test,branch,_=prepare[2]["inner"]
    expect(test,("target.geometry.operator bool",))
    fetch,fail,keep,save=branch["inner"]
    owner=arrow("target.geometry","target")
    expect(init(fetch,"table"),((owner,"resolve"),("this.doc.operator QTextDocument *",)))
    checked(early(fail,False)==("!","table"),"inverse must acquire the actual target")
    retained=lower(expr(init(keep,"keep")),{("cursor.hasSelection",):"selected",
                          ("operator==",("cursor.currentTable",),"table"):"sameTable"})
    expect(save,("=","inverse",("shape",owner,"table",("if","keep",("cursor.anchor",),"target.anchor"),
                                 ("if","keep",("cursor.position",),"target.position"))))
    changed=lower(expr(unique(unique(history["gridChange"])["inner"])),{
       (">=","this.grid.block","0"):"bound",("==","removed","added"):"(Nat.eqb removed added)",
       "this.resizing":"resizing","this.restoring":"restoring","this.automatic":"automatic"})
    check,record=history["record"][10]["inner"]
    expect(check,("&&",("!","this.projecting"),("this.gridChange","removed","added")))
    old,now,both=record["inner"]
    expect(init(old,"old"),("this.grid.resolve",("this.mirror.get",)))
    expect(init(now,"now"),("this.grid.resolve",("this.doc.operator QTextDocument *",)))
    expect(both["inner"][0],("&&","old","now"))
    prior,save,_,write,*_=both["inner"][1]["inner"]
    expect(init(prior,"prior"),("shape","this.grid","old","this.resizeAnchor","this.resizePosition"))
    fresh=lower(expr(save["inner"][0]),{"this.automatic":"automatic","this.resizeRecorded":"recorded"})
    expect(save["inner"][1]["inner"][5],("this.past.append","prior"))
    expect(write["inner"][1],((("rect","this.grid","now"),"restore"),("this.mirror.get",)))
    return f"""
Definition gridChange (bound:bool) removed added (resizing restoring automatic:bool) := {changed}.
Definition recordOnce (automatic recorded:bool) := {fresh}.
Definition takeSlot c j := {pick}.
Fixpoint captureRow (f:Contents) r j remaining : list (nat*Property) :=
 match remaining with
 | 0=>[]
 | S n=>let c:=f r j in
   let rest:=captureRow f r (S j) n in
   if takeSlot c j then (j,attributes c)::rest else rest
 end.
Definition captureShape k t a p :=
 geometry k (match targetRow k with
 | None=>TableStyle (frameFormat (shape t))
 | Some r=>Paddings (captureRow (cells t) r 0 (expectedCols k)) end) a p.
Definition vertical old current :=
 let same:=Nat.eqb (otherProperties current) (otherProperties old) in
 property (topPad old) (bottomPad old)
          (if same then otherProperties old else otherProperties current)
          (hostIndex current) (body current).
Fixpoint restoreRow (xs:list (nat*Property)) r (f:Contents) :=
 match xs with
 | []=>f
 | (j,old)::rest=>restoreRow rest r (updateCell f r j (vertical old (attributes (f r j))))
 end.
Definition applyShape s t :=
 match targetRow (address s),shapeData s with
 | None,TableStyle fmt=>setFrameStyle t fmt
 | Some r,Paddings xs=>setContents t (restoreRow xs r (cells t))
 | _,_=>t end.
Definition shapeStep s d (selected sameTable:bool) a p :=
 match resolveTarget (address s) d true false with
 | None=>None
 | Some t=>let keep:={retained} in
    let back:=captureShape (address s) t (if keep then a else start s) (if keep then p else stop s) in
    Some (applyShape s t,back)
 end.
"""


def group_program(edit):
    resetA,resetB,compare=edit["sameCellFormat"]
    expect(resetA,("a.setObjectIndex",("-","1")))
    expect(resetB,("b.setObjectIndex",("-","1")))
    returned(compare,("operator==","a","b"))
    rank,left,right,choice,*_=edit["sameGroup"]
    rejected=lower(early(rank,False),{"before":"(negb (Nat.eqb n 0))","after":"(negb (Nat.eqb m 0))",
        ("!=",("old.blockNumber",),("now.blockNumber",)):"(negb (Nat.eqb (blockRank a) (blockRank b)))",
        ("!=",("old.position",),("now.position",)):"(negb (Nat.eqb (blockPos a) (blockPos b)))",
        ("!=",("-",((("old.document",),"blockCount"),),"before"),
              ("-",((("now.document",),"blockCount"),),"after")):
          "(negb (Nat.eqb (totalBlocks a-n) (totalBlocks b-m)))"})
    expect(init(left,"left"),current("old"))
    expect(init(right,"right"),current("now"))
    expect(choice["inner"][0],("||","left","right"))
    gate,get,answer=choice["inner"][1]["inner"]
    compared={("!=",("left."+f,),("right."+f,)):
              f"(negb (Nat.eqb ({g} (grid a)) ({g} (grid b))))"
              for f,g in [("firstPosition","frameStart"),("rows","rowCount"),("columns","columnCount")]}
    compared.update({"left":"true","right":"true",
      ("operator!=",("left.format",),("right.format",)):"(negb (Nat.eqb (frameFormat (grid a)) (frameFormat (grid b))))"})
    mismatch=lower(early(gate,False),compared)
    checked([(v["name"],expr(v["inner"][-1])) for v in get["inner"]]==
      [("a",("left.cellAt",("old.position",))),("b",("right.cellAt",("now.position",)))],"lookup cell by block")
    keys={("==",("a."+f,),("b."+f,)):f"(Nat.eqb ({g} x) ({g} y))" for f,g in
          [("row","cellRow"),("column","cellColumn"),("rowSpan","rowSpan"),("columnSpan","columnSpan")]}
    keys.update({("a.isValid",):"(validCell x)",("b.isValid",):"(validCell y)",
                 ("sameCellFormat",("a.format",),("b.format",)):"(Nat.eqb (cellProperties x) (cellProperties y))"})
    for row,count,cell,loc,num,side in [("old","before","a","a","n","x"),("now","after","b","b","m","y")]:
        keys[("<=",("+",(row+".blockNumber",),count),("+",(((cell+".lastCursorPosition",),"blockNumber"),),"1"))]=(
            f"(Nat.leb (blockRank {loc}+{num}) (endRank {side}+1))")
    same=lower(expr(unique(answer["inner"])),keys)
    return f"""
Definition displaced a n b m := {rejected}.
Definition otherFrame a b := {mismatch}.
Definition compatible a n b m :=
 let x:=atCell a in let y:=atCell b in {same}.
Definition sameGroup a n b m :=
 if displaced a n b m then false else
 if otherFrame a b then false else compatible a n b m.
"""


def extent_program(edit,history):
    invalid,_,frame,*_=edit["extent"]
    checked(early(invalid,"0")==("!",("first.isValid",)),"valid first paragraph")
    lookup,present,branch=frame["inner"]
    expect(init(lookup,"table"),current("first"))
    expect(present,"table")
    first,range_,start,loop,end=branch["inner"]
    expect(init(first,"cell"),("table.cellAt",("first.position",)))
    reject=lower(early(range_,"0"),{("cell.isValid",):"(validCell c)",
                              (">","end",("cell.lastPosition",)):"(Nat.ltb (cellLast c) stop)"})
    expect(init(start,"count"),"0")
    init_,_,test,advance,body=loop["inner"]
    expect(init(init_,"b"),"first")
    more=lower(expr(test),{("b.isValid",):"(usable b)",("<=",("b.position",),"end"):"(Nat.leb (rowStart b) stop)"})
    expect(advance,("operator=","b",("b.next",)))
    guard,inc=body["inner"]
    abort=lower(early(guard,"0"),{("b.textList",):"(listed b)",("!=",current("b","currentFrame"),"table"):
                                 "(negb (sameFrame b))"})
    expect(inc,("++","count"))
    returned(end,"count")
    rec=history["record"]
    expect(rec[14],("normalizeExtent","before","oldEnd","after","newEnd"))
    expect(init(rec[15],"newCount"),("extent","after","newEnd"))
    checked(expr(init(rec[16],"oldCount"))[-1]==("extent","before","oldEnd"),"extent on mirror")
    within=lower(expr(init(rec[17],"local")),{"this.resizing":"resizing",("<","this.grid.block","0"):"noGrid",
        (">","oldCount","0"):"(Nat.ltb 0 n)",(">","newCount","0"):"(Nat.ltb 0 m)","source":"false",
        ("sameGroup","before","oldCount","after","newCount"):"(sameGroup a n b m)"})
    expect(init(rec[18],"closed"),False)
    expect(init(rec[20],"block"),("if","local",("after.blockNumber",),("-","1")))
    save=rec[21]["inner"][1]["inner"][0]["inner"][1]["inner"][0]["inner"][-1]["inner"][0]
    expect(save,("this.past.append",("capture",("this.mirror.get",),"block",("+","pos","removed"),"pos",
                                      "oldCount","newCount","closed")))
    # A failed cell check may attempt closedRun, but its first cursor
    # is in a child frame and must fail the root-frame test.
    rows=edit["closedRun"]
    expect(init(rows[1],"root"),((("first.document",),"rootFrame"),))
    checked(early(rows[4]["inner"][-1]["inner"][0],False)==
            ("||",("!",("first.isValid",)),("!=",current("first","currentFrame"),"root")),"cell cannot reenter root route")
    return f"""
Fixpoint extentLoop (bs:list ObservedRow) stop count :=
 match bs with
 | []=>count
 | b::more=>if {more} then
    if {abort} then 0 else extentLoop more stop (S count)
   else count end.
Definition extent (bs:list ObservedRow) c stop :=
 match bs with
 | []=>0
 | first::_=>if negb (usable first) then 0 else
   if {reject} then 0 else extentLoop bs stop 0 end.
Definition useLocal a n b m (resizing noGrid:bool) := {within}.
Definition cellRoute a bs oldEnd b cs newEnd :=
 let n:=extent bs (atCell a) oldEnd in
 let m:=extent cs (atCell b) newEnd in
 if useLocal a n b m false true then Some (blockRank b,n,m) else None.
"""


def frames_program(state,history):
    choice=state["range"][1]["inner"]
    expect(choice[0],("<","block","0"))
    expect(choice[1],("c.select","Document"))
    cap=state["capture"]
    expect(cap[3]["inner"][0],("&&",(">=","block","0"),("||","closed",("first.currentList",))))
    terms=expr(init(cap[4],"result"))
    checked(terms[1:9]==("block","count","replaceCount",("construct","QTextDocumentFragment","c"),
          ("first.blockFormat",),("first.blockCharFormat",),"anchor","pos"),"full selection snapshot")
    restore=state["restore"]
    checked(early(restore[0],(arrow("this.geometry","restore"),"doc"))==("this.geometry.operator bool",),
            "geometry never falls through to the document fragment")
    expect(init(restore[1],"c"),("range","doc","this.block","this.replaceCount"))
    expect(restore[4],("c.removeSelectedText",))
    reset,load,place,find,fmt,index,write,_,init_=restore[5]["inner"][2]["inner"]
    expect(reset["inner"][0],("&&",("<","this.block","0"),("c.currentList",)))
    expect(init(load,"saved"),("this.fragment",))
    send=lower(expr(place["inner"][0]),{("saved.isEmpty",):"(fragmentEmpty (selected s))"})
    expect(place["inner"][1],("c.insertFragment","saved"))
    expect(init(find,"first"),("if",("<","this.block","0"),("doc.begin",),("doc.findBlockByNumber","this.block")))
    expect(init(fmt,"bf"),"this.format")
    expect(index,("bf.setObjectIndex",((("first.blockFormat",),"objectIndex"),)))
    expect(write,("first.setBlockFormat","bf"))
    expect(init_["inner"][0],("ownsInitial","first"))
    expect(init_["inner"][1],("first.setBlockCharFormat","this.initial"))
    checked(early(state["ownsInitial"][1],True)==("!", "table"),"ordinary root owns initial format")
    step=history["step"]
    lam=unique(n for n in walk(step[16]) if n.get("kind")=="LambdaExpr")["inner"][-1]["inner"]
    inverse=unique(lam[2]["inner"][-1]["inner"])
    assign,dest,call=expr(inverse)
    checked((assign,dest,call[:3],call[-1])==("=","inverse",("capture","this.doc","target.block"),
             "target.closed"),"capture before restore")
    names={"target.count":"(oldCount s)","target.replaceCount":"(newCount s)",
           ("cursor.anchor",):"a",("cursor.position",):"p"}
    args=" ".join(names[x] for x in call[3:7])
    replay=init(step[28],"restore")["inner"][-1]["inner"]
    expect(replay[5],("part.restore",("this.doc.operator QTextDocument *",)))
    expect(replay[6]["inner"][0],("<","part.block","0"))
    expect(replay[6]["inner"][1],("this.sync",))
    park=state["park"]
    skip=lower(early(park[10],None),{("this.content.isEmpty",):"empty",("this.parkedFragment.operator bool",):"parked"})
    expect(park[14],((("construct","QTextCursor",("&","copy")),"insertFragment"),"this.content"))
    stopFrame=lower(early(park[15],None),{
        ((((("copy.rootFrame",),"childFrames"),),"isEmpty"),):"(negb frames)"})
    item=park[17]["inner"][-1]["inner"]
    checked(early(item[0],None)==("b.textList",),"list must remain materialized")
    loop=item[2]["inner"][-1]["inner"]
    expect(init(loop[0],"run"),("i.fragment",))
    stopObject=lower(early(loop[1],None),{("!=",((("run.charFormat",),"objectType"),),"NoObject"):"hasObject"})
    expect(park[-2],("operator=","this.parkedFragment",("move","blocks")))
    expect(park[-1],("operator=","this.content",("defaultValue","const QTextDocumentFragment")))
    checked(early(state["fragment"][0],"this.content")==("!",("this.parkedFragment.operator bool",)),
            "preserved frame or object")
    return f"""
(* In the whole-document route the block argument is negative. The
   cursor covers all cells except the first header (no trailing dummy).
   The stored counts still travel to State::capture in the other direction. *)
Definition captureWhole (doc:Blocks) a p n m :=
 match doc with
 | []=>None
 | head::_=>Some (whole n m a p (paragraph head) (initial head)
      (fragmentCells (tape doc) 0 (length (tape doc)-1)))
 end.
Definition restoreWhole s :=
 Header (firstFormat s) (firstFace s)::
 (if {send} then selected s else []).
Definition inverseWhole (doc:Blocks) s a p := captureWhole doc {args}.
Definition keepResident (empty parked frames hasList hasObject:bool) :=
 if {skip} then true else if {stopFrame} then true else
 if hasList then true else if {stopObject} then true else false.
"""


def table_program(grid,shape,ctor,state,history,edit):
    return ("""From Corelib Require Import Lists.ListDef.
Require Import EditRender FragmentState TableState.
""" + target_program(grid) + geometry_program(shape,ctor,state,history) +
            group_program(edit) + extent_program(edit,history) + normalize_program(edit,history) +
            frames_program(state,history) + root_program(edit,history))


def extract_table_history():
    header="editor/undohistory.h"
    grid=methods(header,"UndoHistory::GridTarget",{"resolve":1})
    shape=methods(header,"UndoHistory::GridState",{"GridState":2,"restore":1,"restorePadding":2})
    ctor=editor_declaration("undohistory.h","UndoHistory::GridState::GridState",
                            "CXXConstructorDecl","GridState",definition=True)
    state=methods(header,"UndoHistory::State",{"capture":7,"range":3,"restore":1,"shape":4,
                                               "park":1,"fragment":0,"ownsInitial":1})
    history=methods(header,"UndoHistory",{"step":2,"record":3,"gridChange":2})
    edit={name:editor_declaration("undohistory.h","EditHistory::"+name,"FunctionDecl",name,
                                  definition=True)["inner"][-1]["inner"]
          for name in ("extent","sameCellFormat","sameGroup","closedRun","normalizeExtent")}
    return table_program(grid,shape,ctor,state,history,edit)


def normalize_program(edit,history):
    # Table branch, both input blocks are valid, neither is a list.
    # The later list / root trimming path cannot trim a cell separator.
    normal=edit["normalizeExtent"]
    for statement,base,end in zip(normal[:2],["old","now"],["oldEnd","newEnd"],strict=True):
        expect(statement["inner"][0],("&&",(base+".isValid",),
            ("==",end,(((base+".document",),"characterCount"),))))
        expect(statement["inner"][1],("--",end))
    earlyOut=lower(early(normal[2],None),{
        ("old.isValid",):"true",("now.isValid",):"true",
        ("<","oldEnd",("+",("old.position",),("old.length",))):"(Nat.ltb x (blockPos (lead a)+firstLength a))",
        ("<","newEnd",("+",("now.position",),("now.length",))):"(Nat.ltb y (blockPos (lead b)+firstLength b))"})
    def method(obj,name):
        return (((obj+".previous",),name),)
    invalid=lower(early(normal[4],None),{
        ("a.isValid",):"(nextValid a)",("b.isValid",):"(nextValid b)",
        ("!=",("a.position",),"oldEnd"):"(negb (Nat.eqb (blockPos (nextSite a)) x))",
        ("!=",("b.position",),"newEnd"):"(negb (Nat.eqb (blockPos (nextSite b)) y))",
        ("!=",method("a","textList"),("old.textList",)):"(negb (sameList a))",
        ("!=",method("b","textList"),("now.textList",)):"(negb (sameList b))",
        ("!=",("construct","bool",("old.textList",)),("construct","bool",("now.textList",))):"false"})
    found,test,apply=normal[6]["inner"]
    expect(init(found,"table"),current("old"))
    trim=lower(expr(test),{
        "table":"true",("==","oldEnd","newEnd"):"(Nat.eqb x y)",
        ("==",current("a"),"table"):"(sameTable a)",
        ("==",current("b"),current("now")):"(sameTable b)",
        ("==",((("table.cellAt",("a.position",)),"firstPosition"),),"oldEnd"):
            "(Nat.eqb (cellStart (atCell (nextSite a))) x)",
        ("sameGroup","old","1","now","1"):"(sameGroup (lead a) 1 (lead b) 1)",
        ("sameGroup","a","1","b","1"):"(sameGroup (nextSite a) 1 (nextSite b) 1)",
        ("operator==","left","right"):"(Nat.eqb (nextFormat a) (nextFormat b))",
        ("sameCellFormat",current("a","blockCharFormat"),current("b","blockCharFormat")):
           "(Nat.eqb (markerFormat a) (markerFormat b))"})
    l,r,finish=apply["inner"]
    expect(l,("--","oldEnd"))
    expect(r,("--","newEnd"))
    returned(finish,None)
    rec=history["record"]
    checked([expr(x["inner"][-1]) for x in rec[13]["inner"]]==[
        ("+","pos","removed"),("+","pos","added")],"use both damage extents")
    candidate=lower(expr(rec[19]["inner"][0]),{
        "local":"false","source":"false","this.resizing":"false",
        ("before.isValid",):"true",("after.isValid",):"true",
        ("==",("before.blockNumber",),("after.blockNumber",)):"(Nat.eqb (blockRank (lead a)) (blockRank (lead b)))",
        ("==",("before.position",),("after.position",)):"(Nat.eqb (blockPos (lead a)) (blockPos (lead b)))"})
    locate,attempt=rec[19]["inner"][1]["inner"]
    checked([expr(v["inner"][-1]) for v in locate["inner"]]==[
        ((("operator->","this.mirror"),"findBlock"),"oldEnd"),
        ((("operator->","this.doc"),"findBlock"),"newEnd")],"look up normalized endpoints")
    retryGate=lower(expr(attempt["inner"][0]),{
        ("lastOld.isValid",):"(endValid a)",("lastNew.isValid",):"(endValid b)",
        ("==",("-",((("operator->","this.mirror"),"blockCount"),),("lastOld.blockNumber",)),
              ("-",((("operator->","this.doc"),"blockCount"),),("lastNew.blockNumber",))):
           "(Nat.eqb (totalBlocks (lead a)-lastRank a) (totalBlocks (lead b)-lastRank b))",
        ("==",("-",("+",("lastOld.position",),("lastOld.length",)),"oldEnd"),
              ("-",("+",("lastNew.position",),("lastNew.length",)),"newEnd")):
           "(Nat.eqb (lastEnd a-x) (lastEnd b-y))"})
    retry=attempt["inner"][1]["inner"]
    checked([expr(x) for x in retry]==[
        ("=","oldCount",("+",("-",("lastOld.blockNumber",),("before.blockNumber",)),"1")),
        ("=","newCount",("+",("-",("lastNew.blockNumber",),("after.blockNumber",)),"1")),
        ("=","local",("=","closed",("&&",("closedRun","before","oldCount"),
                                         ("closedRun","after","newCount"))))],"closed-run fallback")
    return f"""
Definition dropSentinel d p := if Nat.eqb p (totalUnits d) then p-1 else p.
Definition trimNeighbor a x b y :=
 if {earlyOut} then false else if {invalid} then false else {trim}.
Definition normalizeExtent a b oldEnd newEnd :=
 let x:=dropSentinel a oldEnd in let y:=dropSentinel b newEnd in
 if trimNeighbor a x b y then (x-1,y-1) else (x,y).
(* In a cell the closedRun retry fails on its first frame check.
   The negative block route does not use the retry's count as a cut. *)
Definition recordScope e pos removed added :=
 let a:=oldSide e in let b:=newSide e in
 let '(x,y):=normalizeExtent a b (pos+removed) (pos+added) in
 match cellRoute (lead a) (oldRows e) x (lead b) (newRows e) y with
 | Some (i,n,m)=>InCell i n m
 | None=>if andb {candidate} {retryGate} then
     AllFrames (lastRank a-blockRank (lead a)+1) (lastRank b-blockRank (lead b)+1)
   else AllFrames (extent (oldRows e) (atCell (lead a)) x)
                   (extent (newRows e) (atCell (lead b)) y)
 end.
"""

def root_program(edit,history):
    # Non-list root prefix. Model both attempts from the same ordered
    # blocks. The terminal block is the one containing the normalized end.
    _,owner,_,count,scan,miss=edit["extent"]
    expect(init(owner,"list"),("first.textList",))
    expect(init(count,"count"),"0")
    begin,_,valid,advance,body=scan["inner"]
    expect(init(begin,"b"),"first")
    expect(valid,("b.isValid",))
    expect(advance,("operator=","b",("b.next",)))
    reject,inc,stop=body["inner"]
    checked(reject["inner"][1]["kind"]=="BreakStmt","abort root extent")
    outside=lower(expr(reject["inner"][0]),{
        ("!=",("b.textList",),"list"):"false",
        ("!=",current("b","currentFrame"),((("b.document",),"rootFrame"),)):"(negb (inRoot b))",
        "list":"false",((("b.text",),"contains"),"ObjectReplacementCharacter","default"):"(hasReplacement b)"})
    expect(inc,("++","count"))
    checked(early(stop,"count")==("<","end",("+",("b.position",),("b.length",))),"stop on containing row")
    returned(miss,"0")

    first,_,_,_,loop,ok=edit["closedRun"]
    checked(early(first,False)==("||",("!",("first.isValid",)),("<=","count","0")),"positive retry length")
    start,_,bound,step,inner=loop["inner"]
    expect(init(start,"i"),"0")
    expect(bound,("<","i","count"))
    expect(step,(",",("++","i"),("operator=","first",("first.next",))))
    frame,check,lists,choice=inner["inner"]
    badFrame=lower(early(frame,False),{("first.isValid",):"true",
                      ("!=",current("first","currentFrame"),"root"):"(negb (inRoot b))"})
    expect(check["inner"][0],((("first.text",),"contains"),"ObjectReplacementCharacter","default"))
    scan=unique(check["inner"][1]["inner"])
    initIt,_,more,advance,runs=scan["inner"]
    expect(init(initIt,"it"),("first.begin",))
    expect(more,("!",("it.atEnd",)))
    expect(advance,("operator++","it"))
    fmt,gate=runs["inner"]
    expect(init(fmt,"f"),((("it.fragment",),"charFormat"),))
    badObject=lower(early(gate,False),{(">=",("f.objectIndex",),"0"):"(indexed f)",
              ("!=",("f.objectType",),"NoObject"):"(objectType f)",("f.isImageFormat",):"(imageFormat f)"})
    expect(init(lists,"list"),("first.textList",))
    expect(choice["inner"][0],"list")
    ownerTest,deny=choice["inner"][2]["inner"]
    expect(ownerTest,(">=",((("first.blockFormat",),"objectIndex"),),"0"))
    returned(unique(deny["inner"]),False)
    returned(ok,True)
    record=history["record"]
    local=lower(expr(init(record[17],"local")),{"this.resizing":"false",("<","this.grid.block","0"):"true",
        (">","oldCount","0"):"(Nat.ltb 0 (rootExtent old))",(">","newCount","0"):"(Nat.ltb 0 (rootExtent new))",
        "source":"false",("sameGroup","before","oldCount","after","newCount"):"grouped"})
    assign=record[19]["inner"][1]["inner"][1]["inner"][1]["inner"][-1]
    retry=lower(expr(assign)[2][2],{("closedRun","before","oldCount"):"(closedRoot old)",
                                     ("closedRun","after","newCount"):"(closedRoot new)"})
    expect(init(record[20],"block"),("if","local",("after.blockNumber",),("-","1")))
    return f"""
(* A non-list interval ends on the row containing the normalized end.
   Empty denotes no valid interval. For each preceding row, end is at
   least position+length. The last row has end < position+length. *)
Record RunInfo := runInfo {{ indexed:bool; objectType:bool; imageFormat:bool }}.
Record RootRow := rootRow {{
 inRoot:bool; hasReplacement:bool; blockIndex:bool; formats:list RunInfo
}}.
Fixpoint rootCount (rows:list RootRow) count :=
 match rows with
 | []=>0
 | b::rest=>if {outside} then 0 else
     match rest with []=>S count | _=>rootCount rest (S count) end
 end.
Definition rootExtent rows:=rootCount rows 0.
Fixpoint objectScan (xs:list RunInfo) :=
 match xs with
 | []=>true
 | f::rest=>if {badObject} then false else objectScan rest end.
Fixpoint closedRows (rows:list RootRow) :=
 match rows with
 | []=>true
 | b::rest=>if {badFrame} then false else
   if andb (hasReplacement b) (negb (objectScan (formats b))) then false else
   if blockIndex b then false else closedRows rest end.
Definition closedRoot rows:=match rows with []=>false | _=>closedRows rows end.
Definition localRoot old new (grouped retryAllowed:bool) :=
 if {local} then true else if retryAllowed then {retry} else false.
Definition rootRankChoice old new grouped retryAllowed rank :=
 if localRoot old new grouped retryAllowed then Some (rank:nat) else None.
"""
