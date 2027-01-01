"""Lower the MD4C-only, row-local escaped delimiter stack."""
if __package__:
    from .frames import methods,expect,init,returned,early
    from .viewport import unique,checked,expr
else:
    from frames import methods,expect,init,returned,early
    from viewport import unique,checked,expr


def extract_escape():
    file="document/inlinescope.h"
    m=methods(file,"Markdown::InlineRows",{"quotedEvent":5,"nested":0,"blockEdge":2})
    m.update(methods(file,"Markdown::InlineRows::EscapeScope",{"feed":5}))
    expect(m["blockEdge"][2],("this.root.stack.clear",))
    return lower(m)


def lower(m):
    returned(unique(m["nested"]),("!",("this.isolated.isEmpty",)))
    edge,pending,top,dispatch=m["feed"]
    expect(edge["inner"][0],("!=","row","this.owner"))
    clear,save=edge["inner"][1]["inner"]
    expect(clear,("this.stack.clear",))
    expect(save,("=","this.owner","row"))
    expect(init(pending,"pending"),("!",("this.stack.isEmpty",)))
    last=("this.stack.last",)
    expect(init(top,"top"),("if","pending",(last,"unit"),"0"))
    expect(dispatch["inner"][0],("step","pending",("&&","pending",(last,"label")),
                                "literal","escaped","top","c"))
    ignore,push,drop,jump,clear,end=dispatch["inner"][1]["inner"]
    for node,kind in ((ignore,"Ignore"),(push,"Push"),(drop,"Drop"),(clear,"Clear")):
        expect(unique(node["inner"][0]["inner"]),kind)
    needed,put,up,leave=push["inner"][1]["inner"]
    expect(init(needed,"needed"),("owes","literal","escaped","c"))
    expect(put,("this.stack.append",("construct","Mark",("fields","c","needed",("label","literal","c")))))
    expect(up["inner"][0],"needed")
    expect(up["inner"][1],("++","target.unresolved"))
    expect(drop["inner"][1]["inner"][0],(("this.stack.takeLast",),"needed"))
    expect(drop["inner"][1]["inner"][1],("--","target.unresolved"))
    expect(clear["inner"][1],("this.stack.clear",))
    checked(all(n["kind"]=="BreakStmt" for n in (ignore["inner"][1],leave,jump,end)),"one case per byte")
    gate,scope,c,entity,quoted,plain,done=m["quotedEvent"]
    checked(early(gate,False)==("&&",("!=","type","MD_TEXT_NORMAL"),("!=","type","MD_TEXT_ENTITY")),
            "only rendered literal punctuation")
    expect(init(scope,"scope"),("if",("this.nested",),("this.isolated.last",),"this.root"))
    expect(init(c,"c"),("operator[]","this.bytes","point"))
    expect(entity["inner"][0],("==","type","MD_TEXT_ENTITY"))
    inspect,stop=entity["inner"][1]["inner"]
    returned(stop,False)
    pending=("!",("scope.stack.isEmpty",))
    expect(inspect["inner"][0],("&&",("&&",("&&",("&&",pending,("<=","count",("-","end","point"))),
            (">","count","2")),("==","c","38")),("==",("operator[]","this.bytes",("-",("+","point","count"),"1")),"59")))
    key,decoded,feed=inspect["inner"][1]["inner"]
    expect(init(key,"name"),("fromLatin1",("this.bytes.sliced",("+","point","1"),("-","count","2"))))
    expect(init(decoded,"value"),("cursorEntity","name"))
    expect(feed["inner"][0],("==",("value.size",),"1"))
    expect(feed["inner"][1],("scope.feed","this.row","target",((("operator[]","value","0"),"toLatin1"),),False,False))
    def slash(i):
        return ("==",("operator[]","this.bytes",("-",i,"1")),"92")
    expect(quoted["inner"][0],("&&",("&&",("&&",("==","count","1"),("!=","c","92")),
                  (">","point","target.first")),slash("point")))
    base,scan,check=quoted["inner"][1]["inner"]
    expect(init(base,"from"),("-","point","1"))
    expect(scan["inner"][0],("&&",(">","from","target.first"),slash("from")))
    expect(scan["inner"][1],("--","from"))
    expect(check["inner"][0],("%",("-","point","from"),"2"))
    call,handled=check["inner"][1]["inner"]
    expect(call,("scope.feed","this.row","target","c",False,True))
    returned(handled,True)
    expect(plain["inner"][0],("||",pending,((("this.bytes.sliced","point","count"),"contains"),"91")))
    begin,_,cond,inc,feed=plain["inner"][1]["inner"]
    expect(init(begin,"i"),"point")
    expect(cond,("&&",("<","i",("+","point","count")),("<","i","end")))
    expect(inc,("++","i"))
    expect(feed,("scope.feed","this.row","target",("operator[]","this.bytes","i"),True,False))
    returned(done,False)
    return program


program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender EscapeKernel.
Record Mark:=mark {unit:nat; needed:bool; rawLabel:bool}.
Definition Stack:=list Mark.
Definition push c l q s:Stack:=mark c (owes l q c) (label l c)::s.
Definition pending (s:Stack):=match s with []=>false|_=>true end.
Definition top (s:Stack):=match s with []=>0|m::_=>unit m end.
Definition inLabel (s:Stack):=match s with []=>false|m::_=>rawLabel m end.
Definition action s c l q:=step (pending s) (inLabel s) l q (top s) c.
Definition feed s n c l q : Stack*nat :=
 match action s c l q with
 | Ignore=>(s,n)
 | Push=>(push c l q s,if owes l q c then S n else n)
 | Drop=>match s with
   | []=>([],n)
   | m::t=>(t,if needed m then Nat.pred n else n) end
 | Clear=>([],n)
 end.
Record Frame:=frame {owner:nat; stack:Stack}.
Definition book:=nat->nat.
Definition store (f:book) i n : book:=fun j=>if Nat.eqb j i then n else f j.
Definition atRow f i := if Nat.eqb i (owner f) then stack f else [].
Definition enter:Frame:=frame 0 [].
Inductive Command :=
 | Start | Stop | Block | Unit (row c:nat) (literal escaped:bool).
Definition update (fs:list Frame) (debt:book) event :=
 match event,fs with
 | Start,_=>(enter::fs,debt)
 | Stop,_::t=>(t,debt)
 | Block,_::t=>(enter::t,debt)
 | Unit i c l q,f::t=>
    let '(s,n):=feed (atRow f i) (debt i) c l q in
    (frame i s::t,store debt i n)
 | _,_=>(fs,debt)
 end.
Fixpoint run fs debt events :=
 match events with
 | []=>(fs,debt)
 | e::t=>let '(next,counts):=update fs debt e in run next counts t
 end.
"""
