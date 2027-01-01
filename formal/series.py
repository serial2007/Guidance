"""Translate fragment admission, inverse rank movement and typing boundaries.

The projection is for visited body documents and normal positive undo
capacities. The transfer starts after checkpoint resolution. Positions here
are nonnegative ranks. Whole frames, resize and version commands have their
own interpreters. Qt list identity is read in the relevant document.
"""
if __package__:
    from .frames import methods, init, expect, returned, early, arrow
    from .viewport import checked, expr, unique, walk, lower
    from .refhistory import inverse
else:
    from frames import methods, init, expect, returned, early, arrow
    from viewport import checked, expr, unique, walk, lower
    from refhistory import inverse


def projection(m):
    p=m["projection"]
    checked(early(p[1],("this.refresh",))==("!","visited"),"unvisited refresh")
    expect(p[2]["inner"][0],(">","this.undoLimit","0"))
    cap,head,more,view,key,stop,archive,origins,save,trim=p[2]["inner"][1]["inner"]
    closed,record=init(cap,"capture")["inner"][-1]["inner"]
    seal=lower(expr(init(closed,"closed")),{("this.sourceLines.isEmpty",):"body",
        ("closedRun",(arrow("this.doc","findBlockByNumber"),"span.first"),"span.before"):"whole"})
    returned(record,("capture",("this.doc.operator QTextDocument *",),"span.first","anchor","position",
                     "span.before","span.after","closed"))
    expect(init(head,"state"),("operator()","capture",("rows.first",),("cursor.anchor",),("cursor.position",)))
    expect(more["inner"][0],(">",("rows.size",),"1"))
    _,_,loop,assign=more["inner"][1]["inner"]
    first,_,test,inc,send=loop["inner"]
    expect(init(first,"i"),"1")
    expect(test,("<","i",("rows.size",)))
    expect(inc,("++","i"))
    expect(send,(arrow("others","push_back"),("operator()","capture",("rows.at","i"),"0","0")))
    expect(assign,("operator=","state.siblings",("move","others")))
    expect(stop,("=","state.restoredStop",("exchange","this.activeStop",("-","1"))))
    expect(archive,("operator=","state.serialized","this.serialized"))
    expect(origins,("operator=","state.origins","this.origins"))
    expect(save,("this.past.append",("move","state")))
    expect(trim["inner"][0],(">",("this.past.size",),"this.undoLimit"))
    expect(trim["inner"][1],("this.past.removeFirst",))
    expect(p[3],("this.future.clear",))
    expect(p[5],("=","this.newCommand",True))
    return f"""
Definition sealProjection (body whole:bool) := {seal}.
Definition selectSpan {{A}} (doc:list A) pos count:=firstn count (skipn pos doc).
Definition storeSpan {{A}} (doc:list A) g :=
 span (left g) (selectSpan doc (left g) (beforeCount g)) (afterCount g).
Definition storeAll {{A}} (doc:list A) groups := map (storeSpan doc) groups.
Definition localOwner doc g :=
 let i:=left g in let n:=beforeCount g in
 sealProjection true (complete (firstn i doc) (selectSpan doc i n) (skipn (i+n) doc)).
"""


def admission(m,state):
    step=m["step"]
    inverse(step)
    lam=unique(n for n in walk(step[16]) if n.get("kind")=="LambdaExpr")["inner"][-1]["inner"]
    checked(early(lam[1],False)==("!",("target.canReplace",("this.doc.operator QTextDocument *",),"target.block")),
            "head validated before inverse")
    stop,reject,empty,at,closed,last,partial=state["canReplace"]
    checked(early(stop,("&&",("<","this.block","0"),("this.items.isEmpty",)))==("<","firstRank","0"),
            "whole frame only")
    invalid=lower(early(reject,False),{("<=","this.count","0"):"(Nat.eqb saved 0)",
       ("<=","this.replaceCount","0"):"(Nat.eqb width 0)",
       (">","firstRank",("-",("doc.blockCount",),"this.replaceCount")):"(Nat.ltb size (pos+width))"})
    checked(early(empty,True)==("this.items.isEmpty",),"opaque item branch")
    expect(init(at,"first"),("doc.findBlockByNumber","firstRank"))
    checked(early(closed,("closedRun","first","this.replaceCount"))=="this.closed","all members owned")
    expect(init(last,"last"),("doc.findBlockByNumber",("-",("+","firstRank","this.replaceCount"),"1")))
    host=lower(expr(unique(partial["inner"])),{("first.textList",):"listed",
        ("==",("extent","first",("last.position",)),"this.replaceCount"):"uniform"})
    loop=lam[3]["inner"][1]["inner"][4]["inner"][-1]["inner"]
    out=lower(early(loop[0],False),{("<","part.block","savedEnd"):"(Nat.ltb (rank part) savedEnd)"})
    more=lower(early(loop[2],False),{("<","first","0"):"false",
            (">=","first",(arrow("this.doc","blockCount"),)):"(Nat.leb size pos)",
            ("part.canReplace",("this.doc.operator QTextDocument *",),("construct","int","first")):
              "(canReplace size pos (length (prior part)) (replacing part) (permit part pos))"})
    # For the head the two ends are zero. Every admissible width is
    # positive, hence the explicit sibling upper bound is redundant there.
    return f"""
Definition canReplace size pos saved width (permitted:bool) :=
 if {invalid} then false else permitted.
Definition ownership (items closed whole listed uniform:bool) :=
 if items then if closed then whole else {host} else true.
Definition rejectPart {{A}} size savedEnd liveEnd (part:Span A) permit :=
 let pos:=rebased savedEnd liveEnd (rank part) in
 orb {out} {more}.
Fixpoint orderedParts {{A}} size savedEnd liveEnd (parts:list (Span A)) permit :=
 match parts with
 | []=>true
 | part::rest=>if rejectPart size savedEnd liveEnd part permit then false else
    orderedParts size (rank part+length (prior part))
      (rebased savedEnd liveEnd (rank part)+replacing part) rest permit end.
Definition attempt {{A}} (doc:list A) permit (parts:list (Span A)) :=
 match parts with
 | []=>None
 | _::_=>if orderedParts (length doc) 0 0 parts permit
    then Some (parts,captureInverse 0 0 parts doc) else None end.
Definition dispatch {{A}} (doc:list A) permit (src dst:list (list (Span A))) :=
 match nativeTransfer false src dst (attempt doc permit) with
 | None=>(false,doc,src,dst)
 | Some (parts,rest,moved)=>(true,replayParts parts doc,rest,moved) end.
"""


def grouping(m,state):
    deny,yes=state["continues"]
    blocked=lower(early(deny,False),{("!=","this.block","rank"):"(negb (Nat.eqb (atRank old) rank))",
        **{("this."+f+".operator bool",):"("+f+" old)" for f in ("siblings","geometry","version","reload")},
        "this.projectionWidth":"(foldedWidth old)"})
    simple=lower(expr(unique(yes["inner"])),{"local":"local",
        ("==","before","1"):"(Nat.eqb before 1)",("==","after","1"):"(Nat.eqb after 1)",
        ("==","this.replaceCount","1"):"(Nat.eqb (nextWidth old) 1)",
        ("==","this.closed","sealed"):"(if closedMode old then sealed else negb sealed)"})
    guard,branch=m["record"][21]["inner"]
    expect(guard,("&&",("!","this.automatic"),("!","this.projecting")))
    push,attach,reset,clear=branch["inner"]
    choice,save=push["inner"]
    test,resize,once,otherwise=expr(choice)
    checked((test,resize,once)==("if","this.resizing",("!","this.resizeRecorded")),"ordinary command branch")
    split=lower(otherwise,{"this.newCommand":"fresh",("this.past.isEmpty",):"empty",
        ((("this.past.last",),"continues"),"block","local","oldCount","newCount","closed"):
          "(continues old rank local before after sealed)"})
    expect(save["inner"][0]["inner"][-1]["inner"][0],
        ("this.past.append",("capture",("this.mirror.get",),"block","pos","pos",
                            "oldCount","newCount","closed")))
    expect(attach["inner"][0],("!",("this.past.isEmpty",)))
    observed,size,rewind,main,others=attach["inner"][1]["inner"]
    expect(init(observed,"recorded"),(("this.past.last",),"recorded"))
    expect(init(size,"length"),("-",(arrow("this.doc","characterCount"),),"1"))
    expect(main,("recorded.record","input.receipt","length"))
    expect(others["inner"][1]["inner"][0]["inner"][-1],"input.extra")
    expect(rewind["inner"][1]["inner"][0]["inner"][-1],"input.extra")
    expect(rewind["inner"][-1],("+=","length",("-","item.removed","item.added")))
    advance,issue=others["inner"][-1]["inner"]
    expect(advance,("+=","length",("-","item.added","item.removed")))
    expect(issue,("recorded.record","item","length"))
    expect(reset,("this.serialized.reset",))
    expect(clear,("this.future.clear",))
    expect(m["record"][22],("=","this.newCommand",("||","this.automatic","this.projecting")))
    return f"""
Record Head := head {{
 atRank:nat; nextWidth:nat; closedMode:bool;
 siblings:bool; geometry:bool; version:bool; reload:bool; foldedWidth:bool
}}.
Definition continues old rank (local:bool) before after (sealed:bool) :=
 if {blocked} then false else {simple}.
Definition splitAt old rank local before after sealed (fresh empty:bool) :=
 {split}.
"""


def series(m,state,ranges):
    return ("""From Corelib Require Import Lists.ListDef.
Require Import EditRender Transfer RefHistoryProgram.
Import LocalLists.
""" + projection(m)+admission(m,state)+grouping(m,state)+receipts(ranges,m)+"""
(* before and after are different coordinates when a later, earlier
   cut shifts the seam. StepRanges uses only the evolving before. *)
Definition Receipt := (nat*nat*nat*nat)%type.
Fixpoint rewindLengths (extra:list Receipt) n:=
 match extra with []=>n | (_,d,_,k)::t=>rewindLengths t (n+d-k) end.
Fixpoint recordRest {A} (items:list Receipt) n (saved:option (list (option A))):=
 match items with []=>saved | (j,d,_,k)::t=>
 let size:=n+k-d in recordRest t size (recordCut saved j d k size) end.
Definition recordGroup {A} (item:Receipt) extra total (saved:option (list (option A))) :=
 let '(j,d,_,k):=item in let size:=rewindLengths extra total in
 recordRest extra size (recordCut saved j d k size).
""")


def extract_series():
    header="editor/undohistory.h"
    m=methods(header,"UndoHistory",{"step":2,"projection":4,"record":3})
    state=methods(header,"UndoHistory::State",{"canReplace":2,"continues":5})
    return series(m,state,methods(header,'UndoHistory::StepRanges',{'record':2,'replay':4}))


def receipts(ranges,history):
    fail,load,first,bad,write,advance=ranges["record"]
    expect(fail["inner"][0],("||",("!",("receipt.operator bool",)),("==","this.before",("-","2"))))
    for stop in (fail,bad):
        disable,exit_=stop["inner"][1]["inner"]
        expect(disable,("=","this.before",("-","2")))
        returned(exit_,None)
    expect(init(load,"c"),("operator*","receipt"))
    expect(first["inner"][0],("==","this.before",("-","1")))
    length,seed=first["inner"][1]["inner"]
    expect(length,("=","this.before",("=","this.after",("+",("-","length","c.added"),"c.removed"))))
    expect(seed["inner"][0],(">","this.before","0"))
    run=unique(n for n in walk(seed) if n.get("kind")=="InitListExpr" and len(n["inner"])==3)
    expect(run,("fields","0","0","this.before"))
    guard=lower(expr(bad["inner"][0]),{("<","c.before","0"):"false",
            (">",("+","c.before","c.removed"),"this.after"):"(Nat.ltb current (pos+removed))",
            ("!=",("+",("-","this.after","c.removed"),"c.added"),"length"):
               "(negb (Nat.eqb (current-removed+added) size))"})
    expect(write,("this.kept.replace","c.before","c.removed","c.added"))
    expect(advance,("=","this.after","length"))
    target,reject,coords,cut,loop,last,ok=ranges["replay"]
    expect(init(target,"target"),("-",("doc.characterCount",),"1"))
    check=lower(early(reject,False),{("<","this.before","0"):"(negb valid)",
       ("!=","length",("if","redo","this.before","this.after")):
           "(negb (Nat.eqb live (if redo then before else after)))",
       ("!=","target",("if","redo","this.after","this.before")):
           "(negb (Nat.eqb target (if redo then after else before)))"})
    checked([(x["name"],expr(x["inner"][-1])) for x in coords["inner"]]==[("x","0"),("y","0")],"gap origin")
    skip,start,count,val,assertion,issue=init(cut,"gap")["inner"][-1]["inner"]
    checked(early(skip,None)==("&&",("==","x","end"),("==","y","next")),"skip zero gap")
    expect(init(start,"at"),("if","redo","y","x"))
    expect(init(count,"inserted"),("if","redo",("-","next","y"),("-","end","x")))
    expect(init(val,"value"),("captureUnits","doc","at","inserted"))
    expect(issue,("ranges.replace","at",("if","redo",("-","end","x"),("-","next","y")),("move","value")))
    expect(loop["inner"][1]["inner"][0]["inner"][-1],"this.kept")
    gap,x,y=loop["inner"][-1]["inner"]
    expect(gap,("operator()","gap","run.original","run.start"))
    expect(x,("=","x",("+","run.original","run.length")))
    expect(y,("=","y",("+","run.start","run.length")))
    expect(last,("operator()","gap","this.before","this.after"))
    returned(ok,True)
    step=history["step"]
    clip=step[35]["inner"]
    expect(clip[0],(">",("to.size",),("if","redo","this.undoLimit","this.redoLimit")))
    expect(clip[1],("to.removeFirst",))
    expect(step[36],("=","this.newCommand",True))
    return f"""
(* OriginRuns observed pointwise. Some is a surviving original unit,
   None is a new one. A negative position is outside this projection. *)
Definition badReceipt current pos removed added size := {guard}.
Definition replayDenied (valid redo:bool) before after live target := {check}.
Fixpoint holes {{A:Type}} n : list (option A) :=
 match n with 0=>[]|S m=>None::holes m end.
Definition recordCut {{A:Type}} (kept:option (list (option A))) pos removed added size :=
 match kept with
 | None=>None
 | Some xs=>if badReceipt (length xs) pos removed added size then None else
   Some (firstn pos xs++holes added++skipn (pos+removed) xs)
 end.
Definition beginCuts {{A:Type}} (original:list A) size removed added :=
 if Nat.eqb (size-added+removed) (length original) then Some (map (@Some A) original) else None.
Record Survivor := survivor {{oldPos:nat;newPos:nat;runLength:nat}}.
Definition applyGap (target current:Text) at_ removed inserted :=
 splice current at_ removed (selectSpan target at_ inserted).
Definition replayGap (redo:bool) target current x y stop next :=
 if redo then applyGap target current y (stop-x) (next-y)
 else applyGap target current x (next-y) (stop-x).
Fixpoint replayRuns (redo:bool) target current n m x y runs :=
 match runs with
 | []=>replayGap redo target current x y n m
 | survivor i j width::rest=>
   replayRuns redo target (replayGap redo target current x y i j)
     n m (i+width) (j+width) rest end.
"""
