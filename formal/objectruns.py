"""Lower block identity, per-UTF-16 object records and both read channels.
The ordered names are the input to the cache key. No claim of hash
injectivity is needed to prove invariance under fragment splitting."""
if __package__:
    from .frames import init,expect,early,returned,checked,expr,strip,methods
    from .viewport import editor_declaration
else:
    from frames import init,expect,early,returned,checked,expr,strip,methods
    from viewport import editor_declaration


def extract_object_runs():
    m={name:editor_declaration("../document/document.h","RichDocument::"+name,"FunctionDecl",name,
                               definition=True)["inner"][-1]["inner"] for name in ("blockTextHash","write","read")}
    return lower(m)


def lower(m):
    frag,fmt,guard,name,count,record=m["blockTextHash"][3]["inner"][-1]["inner"]
    expect(guard["inner"][0],("!",("cf.isImageFormat",)))
    expect(init(name,"name"),((((("cf.toImageFormat",),"name"),),"toUtf8"),))
    expect(init(count,"count"),("if","legacy","1",("frag.length",)))
    start,_,limit,step,part=record["inner"]
    expect(init(start,"i"),"0")
    expect(limit,("<","i","count"))
    expect(step,("++","i"))
    expect(part["inner"][1],("digest.addData","name"))
    writer=m["write"][3]["inner"][-1]["inner"]
    for index,dest,var in ((26,"images","imageRun"),(29,"formulas","run")):
        block=writer[index]["inner"][-1]["inner"]
        if index==26:
            expect(block[2]["inner"][0],("||",("!",("cf.isImageFormat",)),("isFormula","cf")))
            block=block[3]["inner"][1]["inner"]
        else:
            expect(block[2]["inner"][0],("!",("isFormula","cf")))
        start,_,limit,step,body=block[-1]["inner"]
        expect(init(start,"n"),"0")
        expect(limit,("<","n",("frag.length",)))
        expect(step,("++","n"))
        expect(body["inner"][0],("operator=",("operator[]",var,"0"),("+",("-",("frag.position",),("b.position",)),"n")))
        expect(body["inner"][1],(dest+".append",var))
    read=m["read"][9]["inner"][-1]["inner"]
    index=init(read[40],"indexObjects")["inner"][-1]["inner"][0]["inner"][-1]["inner"]
    expect(init(index[0],"at"),((((("record.toArray",),"at"),"0"),"toInt"),("-","1")))
    expect(index[1]["inner"][0],("claimed.contains","at"))
    expect(index[1]["inner"][1],("duplicates.insert","at"))
    expect(index[2],("claimed.insert","at"))
    expect(read[41],("operator()","indexObjects","images"))
    expect(read[42],("operator()","indexObjects","formulas"))
    loc,reject,left,right,hit=init(read[43],"selectObject")["inner"][-1]["inner"]
    expect(init(loc,"start"),((("range.at","0"),"toInt"),("-","1")))
    checked(early(reject,False)==("||",("||",("||",("<","start","0"),(">=","start",("-",("b.length",),"1"))),
          ("duplicates.contains","start")),("operator!=",("doc.characterAt",("+",("b.position",),"start")),
          "ObjectReplacementCharacter")),"one unique object in the current paragraph")
    expect(left,("c.setPosition",("+",("b.position",),"start"),"default"))
    expect(right,("c.setPosition",("+",("c.position",),"1"),"KeepAnchor"))
    returned(hit,((("c.charFormat",),"isImageFormat"),))
    for index,size in ((44,"3"),(45,"6")):
        gate=read[index]["inner"][-1]["inner"][1]
        cond=expr(gate["inner"][0])
        checked(gate["inner"][1]["kind"]=="ContinueStmt" and
                cond[2]==("!",("operator()","selectObject","range")),"skip invalid record")
        while cond[0]=="||":
            cond=cond[1]
        checked(cond==("<",("range.size",),size),"complete metadata")
    return program


program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender SourceLex.
Inductive Object:=Formula (data:Text) (mode:bool) | Image (path title:Text) (size angle:nat).
Record Fragment:=fragment {bits:Text; meta:option Object; count:nat}.
Fixpoint repeat {A:Type} (x:A) n:=match n with 0=>[]|S k=>x::repeat x k end.
Definition names (legacy:bool) f:=match meta f with
 | Some _=>repeat (bits f) (if legacy then 1 else count f)
 | None=>[] end.
Fixpoint entries (base n:nat) (v:Object):=match n with
 | 0=>[] | S k=>(base,v)::entries (S base) k v end.
Fixpoint record offset (fs:list Fragment):list (nat*Object):=
 match fs with []=>[] | f::t=>
 let rest:=record (offset+count f) t in
 match meta f with None=>rest|Some v=>entries offset (count f) v++rest end end.
Fixpoint claims i (xs:list (nat*Object)):=match xs with []=>0 | (k,_)::t=>
 (if Nat.eqb k i then 1 else 0)+claims i t end.
Definition selectObject all index size object image:=
 match index with None=>None|Some i=>
 if andb (andb (andb (Nat.ltb i size) (Nat.eqb (claims i all) 1)) object) image
 then Some (i,S i) else None end.
"""
