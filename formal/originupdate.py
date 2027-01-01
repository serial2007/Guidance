"""Lower the ordered-piece projection of OriginRuns updates. Authored
pieces have an empty original projection. Buffer identity and page storage
are opaque. A merge additionally needs contiguity on both axes."""
if __package__:
    from .frames import methods, init, expect, early, returned, arrow, expr, checked
else:
    from frames import methods, init, expect, early, returned, arrow, expr, checked


def extract_update():
    src = "document/sourceformat.cpp"
    ns = "SourceFormat::OriginRuns"
    m = methods(src,ns,dict(stitch=2,clip=3,join=2,splice=6,intact=1,describe=3,description=1,gapAt=2))
    m.update(methods(src,ns+"::Piece",dict(slice=2)))
    m.update(methods("document/sourceformat.h",ns+"::Piece",dict(adjacent=1,retained=0)))
    m.update(methods("document/sourceformat.h",ns+"::Gap",dict(current=1)))
    return lower(m)


def lower(m):
    returned(m["current"][0],("&&",("&&",("operator==","this.revision","runs.root.node"),
        ("==","this.shift","runs.root.shift")),("operator==","this.tail","runs.endWriting")))
    epoch=("!",("g.current",("*","this")))
    checked(early(m["description"][0],"nullptr")==epoch,"read view")
    gate=early(m["describe"][1],False)
    while gate[0]=="||":
        gate=gate[1]
    checked(gate==epoch,"write view")
    returned(m["gapAt"][-1],("rect",("*","this"),"left",("-","right","left"),"start",("-","end","start")))
    change,empty,basis,lookup,answer=m["intact"]
    checked(early(change,False)==("||",("||","this.editedEnd",("this.endWriting.operator bool",)),
                                   ("!=","length",("this.covered",))),"whole length")
    checked(early(empty,("!",("this.root.node.operator bool",)))==("!","length"),"empty")
    checked(early(basis,False)==("||",("||",("||",("!",("this.root.node.operator bool",)),
        ("this.root.first",)),("!=",("this.root.end",),"length")),("!=",arrow("this.root.node","originals"),"1")),"one run")
    expect(init(lookup,"r"),("this.containing","0"))
    returned(answer,("&&",("&&",("!","r.original"),("==","r.length","length")),
                     ("!",(((("edge","this.root",False),"writing"),"operator bool"),))))
    returned(m["retained"][0],("this.buffer.isNull",))
    returned(m["adjacent"][0],("&&",("&&",("&&",("&&",("&&",("==",("this.end",),"b.start"),
        ("==",("+","this.original","this.length"),"b.original")),("==",("this.retained",),("b.retained",))),
        ("operator==","this.writing","b.writing")),("==","this.bufferStart","b.bufferStart")),
        ("==",("this.buffer.constData",),("b.buffer.constData",))))
    _,all_,*cut=m["slice"]
    checked(early(all_,None)==("&&",("!","skip"),("==","count","this.length")),"whole")
    checked(list(map(expr,cut[:4]))==[("+=","this.start","skip"),("+=","this.original","skip"),
        ("=","this.length","count"),("this.writing.reset",)],"slice")
    clip=m["clip"]
    expect(init(clip[3],"i"),("t.lower","pos"))
    case=clip[5]["inner"][1]["inner"][2]
    test,head,tail=case["inner"]
    expect(test,"prefix")
    expect(head["inner"][-1]["inner"][0],("<","last.start","pos"))
    expect(head["inner"][-1]["inner"][1]["inner"][0],("last.slice","0",("-","pos","last.start")))
    expect(init(tail["inner"][1],"skip"),("qMax","0",("-","pos","first.start")))
    expect(tail["inner"][2],("first.slice","skip",("-","first.length","skip")))
    expect(init(clip[6],"part"),("clip",("t.child","i"),"pos","prefix"))
    s=m["splice"]
    checked([expr(v["inner"][-1]) for v in s[1]["inner"]]==[("+","pos","removed"),("-","added","removed")],"seams")
    items,count,reserve,first,before,cut,add,after,done,pack=s[2]["inner"][1]["inner"]
    expect(init(first,"first"),("if","count",("t.lower","pos"),"0"))
    def loop(node,a,b):
        start,_,limit,inc,body=node["inner"]
        expect(init(start,"n"),a)
        expect(limit,("<","n",b))
        expect(inc,("++","n"))
        return body
    expect(loop(before,"0","first"),("items.append",("t.piece","n")))
    cutGate,part=cut["inner"]
    expect(cutGate,("<","first","count"))
    expect(init(part["inner"][0],"a"),("t.piece","first"))
    gate,left=part["inner"][1]["inner"]
    expect(gate,("<","a.start","pos"))
    expect(left["inner"][0],("a.slice","0",("-","pos","a.start")))
    expect(left["inner"][1],("items.append","a"))
    expect(add["inner"][0],("!",("buffer.isEmpty",)))
    expect(add["inner"][1],("items.append",("construct","Piece",("fields",("fields","pos","0","added"),"0","buffer","writing"))))
    b,skip,piece,delta,merge=loop(after,("if","count",("t.lower","end"),"0"),"count")["inner"]
    expect(init(b,"b"),("t.piece","n"))
    expect(init(skip,"skip"),("qMax","0",("-","end","b.start")))
    expect(piece,("b.slice","skip",("-","b.length","skip")))
    expect(delta,("+=","b.start","shift"))
    expect(merge["inner"][0],("&&",("&&",("!","added"),("!",("items.isEmpty",))),((("items.last",),"adjacent"),"b")))
    expect(merge["inner"][1],("+=",(("items.last",),"length"),"b.length"))
    expect(merge["inner"][2],("items.append","b"))
    expect(init(s[3],"i"),("qMin",("t.lower","pos"),("-",("t.count",),"1")))
    expect(init(s[4],"child"),("t.child","i"))
    guard,body=s[5]["inner"]
    expect(guard,("||",("&&","added",("||",("==","i",("-",("t.count",),"1")),("<=","end",("child.end",)))),
                  ("&&",("&&",("!","added"),(">","pos",("child.first",))),("<","end",("child.end",)))))
    part,direct,split,lists,prior,following,join=body["inner"]
    expect(init(part,"part"),("splice","child","pos","removed","added","buffer","writing"))
    children,strip,set_,shift,result,restore,ret=direct["inner"][1]["inner"]
    expect(strip,("-=","part.shift","t.shift"))
    expect(set_,("operator=",("operator[]","children","i"),("move","part")))
    expect(loop(shift["inner"][1],("+","i","1"),("children.size",)),("+=",(("operator[]","children","n"),"shift"),"shift"))
    expect(restore,("=","result.shift","t.shift"))
    returned(ret,"result")
    split=split["inner"][1]["inner"]
    expect(loop(split[2],"0","i"),("children.append",("t.child","n")))
    expect(loop(split[3],"0",("part.count",)),("children.append",("part.child","n")))
    expect(loop(prior,"0","i"),("left.append",("t.child","n")))
    for node,dest in ((split[4],"children"),(following,"right")):
        next_,shift,append=loop(node,("+","i","1"),("t.count",))["inner"]
        expect(init(next_,"next"),("t.child","n"))
        expect(shift,("+=","next.shift","shift"))
        expect(append,(dest+".append","next"))
    expect(init(s[6],"left"),("clip","t","pos",True))
    expect(init(s[7],"right"),("clip","t","end",False))
    expect(s[8]["inner"][1],("+=","right.shift",("-","added","removed")))
    returned(s[-1],("join",("join","left","middle"),"right"))
    returned(m["join"][-1],("branch",("stitch","a","b")))
    return program


program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender OwnerPath PageProgram.
Definition current (root displacement tail:bool):=andb (andb root displacement) tail.
Definition intact (edited note:bool) size units (present:bool) a b n orig span (annotation:bool):=
 if orb (orb edited note) (negb (Nat.eqb size units)) then false else
 if Nat.eqb size 0 then negb present else
 if orb (orb (orb (negb present) (negb (Nat.eqb a 0))) (negb (Nat.eqb b size)))
        (negb (Nat.eqb n 1)) then false else
 andb (andb (Nat.eqb orig 0) (Nat.eqb span size)) (negb annotation).
Definition slice r shift size:=kept (live r+shift) (original r+shift) size.
Definition leftPart p r:=
 if Nat.leb (live r+width r) p then [r]
 else if Nat.ltb (live r) p then [slice r 0 (p-live r)] else [].
Definition shiftPart stop start r :=
 if Nat.leb (live r+width r) stop then [] else
 let k:=stop-live r in
 let v:=slice r k (width r-k) in
 [kept (start+(live v-stop)) (original v) (width v)].
Definition project p removed added rs:=
 flat_map (leftPart p) rs ++ flat_map (shiftPart (p+removed) (p+added)) rs.
Definition merge a b:=kept (live a) (original a) (width a+width b).
Definition contiguous a b:=
 andb (Nat.eqb (live a+width a) (live b)) (Nat.eqb (original a+width a) (original b)).
"""
