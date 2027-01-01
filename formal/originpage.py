"""Search a page of OriginRuns. Use the same bisection as Metadata.
Slots have logical (already shifted) endpoints. A cold page read is a
snapshot observation, independent of how that snapshot was stored."""
if __package__:
    from .frames import methods, init, expect, returned, arrow, expr, checked
else:
    from frames import methods, init, expect, returned, arrow, expr, checked


def extract_pages():
    src = "document/sourceformat.cpp"
    m = methods(src,"SourceFormat::OriginRuns::Tree",
                dict(first=0,end=0,count=0,lower=1,child=1,piece=1))
    m.update(methods(src,"SourceFormat::OriginRuns",dict(leaf=1,branch=1,neighbour=3)))
    return lower(m)


def lower(m):
    first,end,height,cold,ch,rows = (arrow("this.node",k) for k in
                                    ("first","end","height","cold","children","entries"))
    frozen=((cold,"operator bool"),)
    read=((arrow(cold,"read")),)
    size=lambda obj: ("construct","int",((obj,"size"),))
    returned(m["first"][0],("+",first,"this.shift"))
    returned(m["end"][0],("+",end,"this.shift"))
    returned(m["count"][0],("if",height,size(ch),("if",frozen,arrow(cold,"count"),size(rows))))
    for k,name,obj,start in [
        ("piece","item",("if",frozen,((read,"at"),"index"),((rows,"at"),"index")),"start"),
        ("child","next",((ch,"at"),"index"),"shift")]:
        a,b,c=m[k]
        expect(init(a,name),obj)
        expect(b,("+=",name+"."+start,"this.shift"))
        returned(c,name)
    vars_,pin,data,loop,out=m["lower"]
    checked([(v["name"],expr(v["inner"][-1])) for v in vars_["inner"]]
            ==[("a","0"),("b",("this.count",))],"full page")
    expect(init(pin,"pinned"),("if",frozen,read,("rect",)))
    expect(init(data,"rows"),("if",frozen,"pinned",rows))
    gate,body=loop["inner"]
    expect(gate,("<","a","b"))
    mid,bound,step=body["inner"]
    expect(init(mid,"i"),("+","a",("/",("-","b","a"),"2")))
    expect(init(bound,"past"),("if",height,((((ch,"at"),"i"),"end"),),((("rows.at","i"),"end"),)))
    checked([expr(n) for n in step["inner"]]==[("<=",("+","past","this.shift"),"pos"),
            ("=","a",("+","i","1")),("=","b","i")],"exclusive partition")
    returned(out,"a")
    for key,seq,elem,initial,length,count in [
        ("leaf","entries","item",(("entries.first",),"start"),"item.length",("item.retained",)),
        ("branch","children","child",((("children.first",),"first"),),
         arrow("child.node","units"),arrow("child.node","originals"))]:
        p=lambda field: arrow("page",field)
        nodes=m[key]
        expect(nodes[0]["inner"][0],(seq+".isEmpty",))
        if key=="branch":
            expect(nodes[1]["inner"][0],("==",("children.size",),"1"))
            returned(nodes[1]["inner"][1],("children.first",))
        expect(nodes[3 if key=="leaf" else 4],("=",p("first"),("=",p("end"),initial)))
        loop,save,result=nodes[-3:]
        expect(loop["inner"][1]["inner"][0]["inner"][-1],("as_const",seq))
        stop,units,originals=loop["inner"][-1]["inner"][-3:]
        expect(stop,("=",p("end"),(elem+".end",)))
        expect(units,("+=",p("units"),length))
        expect(originals,("+=",p("originals"),count))
        expect(save,("operator=",p(seq),("move",seq)))
        returned(result,("fields",("move","page"),"fieldDefault"))
    # Direction, recursive scan, pruning, and the leaf hit are also checked
    # in ownerpath.gaps together with gapAt and its caller.
    guard,direction,loop,fail=m["neighbour"]
    expect(init(direction,"i"),("if","previous",("qMin",("t.lower",("-","at","1")),("-",("t.count",),"1")),
           ("t.lower","at")))
    return program


program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender Metadata OwnerPath ColumnKernel.
Record Slot:=slot { startPage:nat; endPage:nat; runs:list Run }.
Definition terminal r (originalPiece:bool):=
 slot (live r) (live r+width r) (if originalPiece then [r] else []).
Fixpoint flatten entries:=match entries with
 | []=>[] | h::tail=>runs h++flatten tail end.
Fixpoint originals entries:=match entries with
 | []=>0 | h::tail=>length (runs h)+originals tail end.
Fixpoint ending entries z:=match entries with
 | []=>z | h::tail=>ending tail (endPage h) end.
Definition page entries:=match entries with
 | []=>slot 0 0 []
 | h::_=>slot (startPage h) (ending entries 0) (flatten entries) end.
Fixpoint pastAt entries i :=match entries,i with
 | [],_=>0 | h::_,0=>endPage h | _::tail,S k=>pastAt tail k end.
Definition lower entries p:=partition (fun i=>Nat.leb (pastAt entries i) p)
 (S (length entries)) 0 (length entries).
Definition prefer (back:bool) (a b:option Run):=
 match a,b with None,_=>b | _,None=>a | _,_=>if back then b else a end.
Fixpoint inspect back p rs:=match rs with
 | []=>None | r::tail=>prefer back
 (if earlier p (live r) (live r+width r) back then Some r else None) (inspect back p tail) end.
Fixpoint walk back p entries:=match entries with
 | []=>None | s::tail=>prefer back (inspect back p (runs s)) (walk back p tail) end.
Definition visibleSlots (back:bool) (entries:list Slot) i:=
 if back then firstn (S (Nat.min i (length entries-1))) entries else skipn i entries.
Definition descend (back:bool) p entries:=
 if Nat.eqb (originals entries) 0 then None else
 if (if back then Nat.leb p (startPage (page entries)) else Nat.leb (endPage (page entries)) p)
 then None else
 match lower entries (if back then p-1 else p) with
 | Some i=>walk back p (visibleSlots back entries i)
 | None=>None end.
"""
