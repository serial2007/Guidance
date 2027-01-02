"""Lower the native receipt -> gap -> cut -> replay path.

The B+ tree supplies an ordered stream of retained runs. The observed
Qt block roles and inline properties remain external observations.
"""
if __package__:
    from .frames import methods, init, expect, early, returned, arrow, expr, lower, checked
else:
    from frames import methods, init, expect, early, returned, arrow, expr, lower, checked


def declarations(stmt):
    return [(v["name"],expr(v["inner"][-1])) for v in stmt["inner"]]


def gaps(m):
    # Flattened stream semantics of the two directional scans. Page
    # summaries, descent and rank lookup are a separate tree obligation.
    guard,direction,loop,fail=m["neighbour"]
    expect(guard["inner"][0],("||",("||",("!",("t.node.operator bool",)),
           ("!",arrow("t.node","originals"))),("if","previous",(">=",("t.first",),"at"),("<=",("t.end",),"at"))))
    expect(init(direction,"i"),("if","previous",("qMin",("t.lower",("-","at","1")),("-",("t.count",),"1")),
           ("t.lower","at")))
    start,_,bound,step,body=loop["inner"]
    expect(init(start,"n"),"i")
    expect(bound,("&&",(">=","n","0"),("<","n",("t.count",))))
    expect(step,("+=","n",("if","previous",("-","1"),"1")))
    branch,child,leaf=body["inner"][0]["inner"]
    expect(branch,arrow("t.node","height"))
    recurse,some,hit=child["inner"][0]["inner"]
    expect(init(recurse,"r"),("neighbour",("t.child","n"),"at","previous"))
    expect(some,("r.operator bool",))
    returned(hit,"r")
    piece,pick=leaf["inner"]
    expect(init(piece,"piece"),("t.piece","n"))
    checked(early(pick,"piece")==("&&",("piece.retained",),
            ("earlier","at","piece.start",("piece.end",),"previous")),"retained neighbours")
    returned(fail,("defaultValue","std::optional<OriginRuns::Run>"))
    gate,pair,start,end,left,right,deny,out=m["gapAt"]
    empty=("defaultValue","std::optional<OriginRuns::Gap>")
    checked(early(gate,empty)==("||",("||",("<","at","0"),(">","at",("this.covered",))),
        ("&&",("this.root.node.operator bool",),("||",("this.root.first",),("!=",("this.root.end",),("this.covered",))))),
        "covered root")
    checked(declarations(pair)==[("a",("neighbour","this.root","at",True)),
            ("b",("neighbour","this.root","at",False))],"two cuts in one root")
    for key,l,r in (("start",start,end),("original",left,right)):
        expect(init(l,"start" if key=="start" else "left"),("if",("a.operator bool",),
               ("+",arrow("a",key),arrow("a","length")),"0"))
        expect(init(r,"end" if key=="start" else "right"),("if",("b.operator bool",),
               arrow("b",key),("this.covered",) if key=="start" else "originalLength"))
    bad=("<","originalLength","0")
    for k in ("start","end","left","right"):
        bad=("||",bad,("<",k,"0"))
    checked(early(deny,empty)==("||",bad,("!",("bounds","start","end","at","left","right","originalLength"))),
            "nonnegative raw and live bounds")
    returned(out,("rect",("*","this"),"left",("-","right","left"),"start",("-","end","start")))
    d=m["describeBodyInput"]
    expect(init(d[0],"base"),"this.bodyBaseline.visible")
    checked(early(d[2],None)==("<","receipt.added","0"),"signed receipt")
    expect(init(d[3],"gap"),("base.runs.gapAt","receipt.after",("construct","int",("base.text.size",))))
    checked(early(d[4],None)==("||",("!",("gap.operator bool",)),("!",("receives",
            arrow("gap","start"),arrow("gap","length"),"receipt.after","receipt.added"))),"entire input")
    checked(early(d[6],None)==("&&",("!",arrow("gap","length")),("!",arrow("gap","removed"))),"real edit")
    expect(init(d[7],"first"),((("this.page.document",),"findBlock"),arrow("gap","start")))
    expect(init(d[8],"grid"),((("construct","QTextCursor","first"),"currentTable"),))
    return """From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel OwnerKernel LocationLoop IndexedRows.
Record Run := kept { live:nat; original:nat; width:nat }.
Record Gap := gap { oldStart:nat; removed:nat; nowStart:nat; added:nat }.
Fixpoint neighbours at_ (rs:list Run) (prior:option Run) : option Run*option Run :=
 match rs with
 | []=>(prior,None)
 | r::tail=>
   let left:=if Nat.ltb (live r) at_ then Some r else prior in
   if Nat.ltb at_ (live r+width r) then (left,Some r) else neighbours at_ tail left
 end.
Definition gapAt n m at_ rs :=
 if Nat.leb at_ m then
 let '(a,b):=neighbours at_ rs None in
 let start:=match a with Some r=>live r+width r | None=>0 end in
 let stop:=match b with Some r=>live r | None=>m end in
 let l:=match a with Some r=>original r+width r | None=>0 end in
 let r:=match b with Some t=>original t | None=>n end in
 if bounds start stop at_ l r n then Some (gap l (r-l) start (stop-start)) else None
 else None.
Definition bindReceipt n m rs at_ count :=
 match gapAt n m at_ rs with
 | Some g=>if receives (nowStart g) (added g) at_ count then
    if andb (Nat.eqb (added g) 0) (Nat.eqb (removed g) 0) then None else Some g
   else None
 | None=>None end.
"""


def cuts(m):
    gate,stop,sides,known,lo,hi,first,last,valid,past,closed,out=m["replacement"]
    empty=("defaultValue","std::optional<Cut>")
    checked(early(gate,empty)==("||",("||",("<","size","0"),("!=",("this.plain.size",),
        ("this.sourceStart.size",))),("!",("permits","0",("this.plain.size",),"pos","removed"))),"column extent")
    expect(init(stop,"end"),("+","pos","removed"))
    checked(declarations(sides)==[("before",("this.at",("-","pos","1"))),("after",("this.at","end"))],
            "retained anchors")
    right=("<","end",("this.plain.size",))
    def invalid(edge):
        return ("||",("<",edge,"0"),(">=",edge,"size"))
    checked(early(known,empty)==("||",("&&","pos",invalid("before.last")),
            ("&&",right,invalid("after.first"))),"missing anchor")
    expect(init(lo,"low"),("if","pos",("+","before.last","1"),"0"))
    expect(init(hi,"high"),("if",right,"after.first","size"))
    expect(init(first,"first"),("if","removed",(("this.at","pos"),"first"),("if","pos","low","high")))
    expect(init(last,"last"),("if","removed",(("this.at",("-","end","1")),"last"),("-","first","1")))
    checked(early(valid,empty)==("||",("||",("<","first","0"),(">=","last","size")),
           ("&&","removed",("<","last","0"))),"selected edges")
    expect(init(past,"past"),("+","last","1"))
    checked(early(closed,empty)==("!",("completeCut","low","first","past","high","size",
            ("!=","removed","0"))),"whole token")
    returned(out,("construct","Cut",("fields","low","first","past","high")))
    expect(init(m["writeCell"][14],"cut"),("map.replacement","offset","g.removed",("construct","int",("original.size",))))
    cut,accept=m["writeParagraph"][20]["inner"][1]["inner"]
    expect(init(cut,"cut"),("map.replacement","offset","g.removed",("construct","int",("raw.size",))))
    copy,erase,replay=accept["inner"][1]["inner"]
    expect(init(copy,"next"),"raw")
    a,z=arrow("cut","first"),arrow("cut","past")
    expect(erase,("next.remove",a,("-",z,a)))
    expect(replay["inner"][0],("this.replaysOwner","block","block","next"))
    start=arrow("owner","first")
    returned(replay["inner"][1],("construct","Written",("fields","g.before","g.removed","0",
        ("+",start,a),("+",start,z),("defaultValue","QString"),*("fieldDefault",)*4,
        ("defaultValue","std::shared_ptr<const Boundary>"))))
    return """Record Cut := cut { low:nat; beginAt:nat; past:nat; high:nat }.
Definition checkedCut lo a z hi size erased :=
 if completeCut lo a z hi size erased then Some (cut lo a z hi) else None.
Definition replacement size visible pos n (column:nat->option Token) :=
 if permits 0 visible pos n then
 let stop:=pos+n in
 let prior:=if Nat.eqb pos 0 then Some 0 else
   match column (pos-1) with Some t=>if Nat.ltb (last t) size then Some (S (last t)) else None
                        | None=>None end in
 let next:=if Nat.ltb stop visible then
   match column stop with Some t=>if Nat.ltb (first t) size then Some (first t) else None
                       | None=>None end else Some size in
 match prior,next with
 | Some lo,Some hi=>if Nat.eqb n 0 then
     let point:=if Nat.eqb pos 0 then hi else lo in checkedCut lo point point hi size false
   else match column pos,column (stop-1) with
   | Some x,Some y=>checkedCut lo (first x) (S (last y)) hi size true
   | _,_=>None end
 | _,_=>None end
 else None.
"""


def replay(m):
    forward,=m["sameOwner"]
    returned(forward,("sameRows","this.page.pureMarkdown","a","last","b","end"))
    loop,fail=m["sameRows"]
    cond,body=loop["inner"]
    expect(cond,("&&",("a.isValid",),("b.isValid",)))
    compare,ends,advance,other=body["inner"]
    checked(early(compare,False)==("!",("sameRow","a","b","pure")),
            "shared full owner admission")
    text,lengths,matched=m["sameRow"]
    checked(declarations(text)==[("x",("a.text",)),("y",("b.text",))],"observed payloads")
    checked(early(lengths,False)==("||",("!=",("x.size",),("-",("construct","qint64",("a.length",)),"1")),
           ("!=",("y.size",),("-",("construct","qint64",("b.length",)),"1"))),"complete block payloads")
    returned(matched,("agrees",("operator==","x","y"),("sameBlockRole","a","b"),
            ("sameInlineContent","a","b","pureMarkdown")))
    a=("operator==","a","last")
    b=("operator==","b","end")
    checked(early(ends,("&&",a,b))==("||",a,b),"simultaneous end")
    expect(advance,("operator=","a",("a.next",)))
    expect(other,("operator=","b",("b.next",)))
    returned(fail,False)
    checked(early(m["sameInlineContent"][7]["inner"][1]["inner"][5],False)==
            ("!=",("isFormula","f"),("isFormula","g")),"object kind")
    mode,*s=m["replaysOwner"]
    expect(init(mode,"pure"),"this.page.pureMarkdown")
    expect(s[2],("this.importBody",("&","parsed"),("this.bodyOwners.contextual","wire"),
            ("defaultValue","const QString"),"Metadata","default","default","default"))
    expect(init(s[3],"grids"),("tables",("&","parsed")))
    expect(init(s[4],"table"),((("construct","QTextCursor","first"),"currentTable"),))
    expect(init(s[7],"other"),("grids.first",))
    checked(early(s[5],("&&",("grids.isEmpty",),("sameRows","pure","first","last",
            ("parsed.begin",),("parsed.lastBlock",))))==("!","table"),"ordinary owner")
    checked(early(s[6],False)==("!=",("grids.size",),"1"),"one grid")
    shape=lower(early(s[8],False),{
        ("!=",("other.rows",),("table.rows",)):"(negb (Nat.eqb rows rows2))",
        ("!=",("other.columns",),("table.columns",)):"(negb (Nat.eqb cols cols2))",
        ("operator!=",("columnAlignment","other"),("columnAlignment","table")):"(negb alignment)",
        "pure":"pure",("sameLayout","other","table"):"layout"})
    frame=lower(early(s[9],False),{
        ("!=",((("parsed.begin",),"length"),),"1"):"(negb (Nat.eqb leading 1))",
        ("!=",((("parsed.lastBlock",),"length"),),"1"):"(negb (Nat.eqb trailing 1))",
        ("!=",("other.firstPosition",),"1"):"(negb (Nat.eqb opening 1))",
        ("!=",("other.lastPosition",),("-",("parsed.characterCount",),"2")):"(negb (Nat.eqb closing bound))"})
    returned(s[10],("sameRows","pure","first","last",((("other.firstCursorPosition",),"block"),),
             ((("other.lastCursorPosition",),"block"),)))
    expect(init(m["saveWrittenBody"][3],"snapshot"),("this.reconcileWritten",
           ("this.freezeWrittenBody","base.runs",("&","text"))))
    s=m["reconcileWritten"]
    emptyDraft=("defaultValue","Frozen")
    checked(early(s[0],emptyDraft)==("||",("||",("!",("recorded.operator bool",)),
           ((arrow("recorded","changes"),"isEmpty"),)),
           ("!",("sameSnapshot",(arrow("recorded","origins"),"text"),"this.markdown"))),
           "a stale draft never supplies a publication")
    checked(early(s[4],emptyDraft)==("!",("plan.operator bool",)),"structural route")
    expect(init(s[1],"doc"),("this.page.document",))
    expect(init(s[2],"revision"),("doc.revision",))
    expect(init(s[3],"plan"),("plan","this.bodyBaseline.visible","this.bodyOwners","doc",
           ("construct","int",("this.markdown.size",))))
    expect(init(s[5],"changes"),arrow("recorded","changes"))
    expect(init(s[8],"i"),"0")
    expect(init(s[11],"different"),False)
    guard,pair,old,merge,begin,scan,empty,wire,failed,check=s[9]["inner"][-1]["inner"]
    checked(early(guard,emptyDraft)==("||","block.replacesParagraph",("==","i",("changes.size",))),
            "structural routing")
    checked(declarations(pair)==[("a","block.raw.first"),("z","block.raw.last")],"owner extent")
    expect(init(old,"old"),((("construct","QStringView","this.markdown"),"sliced"),"a",("-","z","a")))
    expect(init(merge,"merged"),"old")
    expect(init(begin,"begin"),"i")
    expect(scan["inner"][0],("&&",("<","i",("changes.size",)),("<=",(("changes.at","i"),"first"),"z")))
    item,stop,replace,inc=scan["inner"][1]["inner"]
    expect(init(item,"change"),("changes.at","i"))
    expect(stop["inner"][0],("&&",("==","change.first","z"),"change.removed"))
    checked(stop["inner"][1]["kind"]=="BreakStmt","positive removal belongs to next owner")
    checked(early(replace,emptyDraft)==("||",("!",("permits","a","z","change.first","change.removed")),
            ("!",("merged.replace",("-","change.first","a"),"change.removed","change.inserted","default"))),
            "only original coordinates")
    expect(inc,("++","i"))
    checked(early(empty,emptyDraft)==("==","i","begin"),"nonempty batch")
    expect(init(wire,"wire"),((("move","merged"),"commit"),))
    checked(early(failed,emptyDraft)==("!",("wire.operator bool",)),"assembly")
    expect(check,("values.append",("operator*","wire")))
    checked(early(s[10],emptyDraft)==("!=","i",("changes.size",)),"partition before replay")
    start,_,guard,inc,body=s[12]["inner"]
    expect(init(start,"j"),"0")
    expect(guard,("<","j",("values.size",)))
    expect(inc,("++","j"))
    block,value,read,choose=body["inner"]
    expect(init(block,"block"),((((arrow("plan","blocks"),),"at")),"j"))
    expect(init(value,"value"),("operator[]","values","j"))
    checked("&" in value["inner"][0]["type"]["qualType"],"update the same candidate")
    expect(init(read,"replayed"),("this.replaysOwner","block.first","block.last","value"))
    expect(choose["inner"][0],("==",("spelling",True,"replayed"),"Export"))
    write,verify,dirty=choose["inner"][1]["inner"]
    expect(write,("operator=","value",("writeOwner","block.first","block.last","this.page.pureMarkdown")))
    checked(early(verify,emptyDraft)==("!",("this.replaysOwner","block.first","block.last","value")),
            "a replacement export must itself replay")
    expect(dirty,("=","different",True))
    freeze,bind,accept=s[13:]
    checked(early(freeze,("this.freezePlan",("operator*","plan"),"values","doc","revision"))==
            "different","publish only the repaired vector")
    changed=lower(early(bind,emptyDraft),{
        ("!=","doc",("this.page.document",)):"newDoc",("!=","revision",("doc.revision",)):"newRevision",
        ("sameSnapshot",(arrow("recorded","origins"),"text"),"this.markdown"):"stable"})
    returned(accept,"recorded")
    return f"""(* Role and inline keys are the observed Qt properties, not
   a hash of visible text. Each key has exact equality. *)
Record Block := block {{ glyphs:Text; role:Text; inlineKey:Text }}.
Definition equal (a b:Text) := if sameText a b then true else false.
Fixpoint sameOwner (xs ys:list Block) :=
 match xs,ys with
 | x::l,y::r=>if agrees (equal (glyphs x) (glyphs y)) (equal (role x) (role y))
                       (equal (inlineKey x) (inlineKey y))
     then match l,r with [],[]=>true | _::_,_::_=>sameOwner l r | _,_=>false end
     else false
 | _,_=>false end.
Definition gridShape rows rows2 cols cols2 alignment pure layout leading trailing opening closing bound :=
 if {shape} then false else negb {frame}.
Record OwnerFrame := ownerFrame {{ ownerHeight:nat; ownerWidth:nat; columnKey:Text; layoutKey:Text }}.
Record Contextual := contextual {{
  foundGrids:list OwnerFrame; ownerLeading:nat; ownerTrailing:nat; ownerOpening:nat; ownerClosing:nat;
  finalEdge:nat
}}.
Definition replayOwner pure (table:option OwnerFrame) (check:bool) c :=
 match table,foundGrids c with
 | None,[]=>check
 | Some live,[parsed]=>
   andb (gridShape (ownerHeight live) (ownerHeight parsed) (ownerWidth live) (ownerWidth parsed)
              (equal (columnKey parsed) (columnKey live)) pure
              (equal (layoutKey parsed) (layoutKey live))
              (ownerLeading c) (ownerTrailing c) (ownerOpening c) (ownerClosing c) (finalEdge c)) check
 | _,_=>false end.
Definition Patch := (nat*nat*Text)%type.
Fixpoint merge a z cursor (s:Text) (ds:list Patch) : option (Text*list Patch) :=
 match ds with
 | []=>Some (selected s cursor (z-cursor),[])
 | (p,n,v)::more=>
   if orb (Nat.ltb z p) (andb (Nat.eqb p z) (negb (Nat.eqb n 0)))
   then Some (selected s cursor (z-cursor),ds)
   else if andb (permits a z p n) (Nat.leb cursor p) then
     match merge a z (p+n) s more with
     | Some (tail,leftover)=>Some (selected s cursor (p-cursor)++v++tail,leftover)
     | None=>None end
   else None end.
(* RangeBuilder runs on the owner's slice. The global cursor orders
   changes, the two UTF-16 checks use offsets relative to that slice. *)
Require Native ReceiptProgram.
Definition localEdges s a z p n :=
 let raw:=selected s a (z-a) in
 andb (Native.seam raw (p-a)) (Native.seam raw (p-a+n)).
Fixpoint readBatch a z cursor s (ds:list Patch) : option (Text*list Patch) :=
 match ds with
 | []=>Some (selected s cursor (z-cursor),[])
 | (p,n,v)::more=>
   if orb (Nat.ltb z p) (andb (Nat.eqb p z) (negb (Nat.eqb n 0)))
   then Some (selected s cursor (z-cursor),ds)
   else if andb (andb (permits a z p n) (Nat.leb cursor p)) (localEdges s a z p n) then
     match readBatch a z (p+n) s more with
     | Some (tail,leftover)=>Some (selected s cursor (p-cursor)++v++tail,leftover)
     | None=>None end
   else None end.
(* Each iteration appends one value, in the exact order of the plan.
   Pair with the original start to name the slot in subsequent proofs. *)
Fixpoint recordedValues (s:Text) (bs:list ReceiptProgram.Owner) (ds:list Patch)
   : option (list (nat*Text)) :=
 match bs with
 | []=>match ds with []=>Some [] | _=>None end
 | b::rest=>
    let '(a,z):=ReceiptProgram.extent b in
    if orb (ReceiptProgram.replaces b) (Nat.eqb (length ds) 0) then None else
    match readBatch a z a s ds with
    | Some (w,pending)=>
      if Nat.eqb (length pending) (length ds) then None else
      match recordedValues s rest pending with
      | Some tail=>Some ((a,w)::tail) | None=>None end
    | None=>None end
 end.
(* The value selected before rechecking any fresh export. *)
Definition reconcile (replayed:bool) (candidate live:Text) :=
 match OwnerKernel.spelling true replayed with Retain=>candidate | Export=>live end.
Definition repairedOffer (check:Text->bool) candidate live :=
 let ok:=check candidate in
 let value:=reconcile ok candidate live in
 if orb ok (check value) then Some value else None.
Definition staleRecorded (newDoc newRevision stable:bool):={changed}.
Record Slot := slot {{ proposal:Text; emitted:Text; replayed:bool }}.
Fixpoint repair (values:list Slot) :=
 match values with
 | []=>(false,[])
 | r::rs=>let '(different,more):=repair rs in
   (orb (negb (replayed r)) different,
    reconcile (replayed r) (proposal r) (emitted r)::more)
 end.
"""


def produce(m):
    return gaps(m)+cuts(m)+replay(m)


def extract_owner_path():
    m=methods("document/sourceformat.h","SourceFormat::CursorMap",{"replacement":3})
    m.update(methods("document/sourceformat.cpp","SourceFormat::OriginRuns",{"gapAt":2,"neighbour":3}))
    m.update(methods("editor/editor.h","Editor",{"describeBodyInput":1,"writeParagraph":2,"writeCell":3,
        "reconcileWritten":1,"replaysOwner":3,"sameOwner":4,"sameRows":5,"saveWrittenBody":0}))
    m.update(methods("document/ownercomparison.h","Markdown::OwnerComparison",dict(sameRow=3,sameInlineContent=3)))
    return produce(m)
