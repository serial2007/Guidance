"""Project the markup-only pass before TeX scans the same UTF-16 input."""
if __package__:
    from .frames import methods,expect,init,returned,early
    from .viewport import expr,strip,unique,walk,checked
else:
    from frames import methods,expect,init,returned,early
    from viewport import expr,strip,unique,walk,checked


def extract_mask():
    m=methods("document/htmlmask.h","Markdown::HtmlMask",dict(attributes=2,literal=3,extent=1,apply=1))
    m.update(methods("document/cssbalance.h","Markdown::MarkupName",dict(prefix=2,starts=2)))
    m.update(methods("document/cssbalance.h","Markdown::StyleBoundary",dict(close=1,barrier=1)))
    return lower(m)


def char(s,i):
    return ((("operator[]",s,i),"unicode"),)


def literals(node):
    return [n["value"] for n in walk(node) if n.get("kind")=="StringLiteral"]


def forward(loop,start_,s,body):
    begin,_,test,step,items=loop["inner"]
    checked(loop["kind"]=="ForStmt" and items["kind"]=="CompoundStmt","source traversal")
    expect(init(begin,"i"),start_)
    expect(test,("<","i",(s+".size",)))
    expect(step,("++","i"))
    body(*items["inner"])


def prefix(m):
    size,loop,done=m["prefix"]
    short=("<",("text.size",),("lower.size",))
    checked(early(size,False)==short,"complete keyword")
    def check(read,fold,reject):
        expect(init(read,"c"),char("text","i"))
        expect(init(fold,"folded"),("if",("&&",(">=","c","65"),("<=","c","90")),("+","c","32"),"c"))
        checked(early(reject,False)==("!=","folded",char("lower","i")),"ASCII keyword equality")
    forward(loop,"0","lower",check)
    returned(done,True)
    end=("==",("text.size",),("lower.size",))
    returned(unique(m["starts"]),("&&",("prefix","text","lower"),("tagEdge",end,("if",end,"0",char("text",("lower.size",))))))


def keyword(n,method,name,word):
    op,arg,key=strip(n)["inner"]
    expect(op,method)
    expect(arg,name)
    checked(literals(key)==['u"'+word+'"'],"structural spelling")


def stylesheet(m):
    scan,done=m["barrier"]
    line=("line.front",)
    expect(scan["inner"][0],("&&",("!",("line.isEmpty",)),("||",("operator==",line,"32"),("operator==",line,"9"))))
    expect(scan["inner"][1],("operator=","line",("line.sliced","1")))
    def at(i):
        return ("if",(">",("line.size",),i),char("line",i),"0")
    returned(done,("&&",("!",("line.isEmpty",)),("lineBarrier",char("line","0"),at("1"),at("2"))))
    state,loop,missing=m["close"]
    expect(init(state,"cursor"),("defaultValue","CssCursor"))
    none=("fields","fieldDefault","fieldDefault")
    def check(read,gate,next_):
        expect(init(read,"c"),("operator[]","this.source","i"))
        expect(gate["inner"][0],("cursor.eligible",))
        stop,tag=gate["inner"][1]["inner"]
        checked(early(stop,none)==("&&",("operator==","c","10"),
                ("barrier",("this.source.sliced",("+","i","1")))),"container barrier")
        expect(tag["inner"][0],("operator==","c","60"))
        rest,end,restart=tag["inner"][1]["inner"]
        expect(init(rest,"rest"),("this.source.sliced","i"))
        keyword(end["inner"][0],"prefix","rest","</style")
        index,space,found=end["inner"][1]["inner"]
        expect(init(index,"j"),("+","i","7"))
        inside=("<","j",("this.source.size",))
        expect(space["inner"][0],("&&",inside,("white",char("this.source","j"))))
        expect(space["inner"][1],("++","j"))
        checked(early(found,("fields","i",("+","j","1")))==
                ("&&",inside,("operator==",("operator[]","this.source","j"),"62")),"full stylesheet end")
        keyword(restart["inner"][0],"starts","rest","<style")
        returned(restart["inner"][1],none)
        expect(next_,("cursor.advance","c"))
    forward(loop,"body","this.source",check)
    returned(missing,none)


def attributes(m):
    quote,loop,miss=m["attributes"]
    expect(init(quote,"quote"),("defaultValue","QChar"))
    none=("-","1")
    def check(read,blank,branch):
        expect(init(read,"c"),("operator[]","text","i"))
        checked(early(blank,none)==("&&",("&&",("operator==","c","10"),(">","i","from")),
                ("operator==",("operator[]","text",("-","i","1")),"10")),"no blank-line crossing")
        test,string,plain=branch["inner"]
        expect(test,("!",("quote.isNull",)))
        close,reset=unique(string["inner"])["inner"]
        expect(close,("operator==","c","quote"))
        expect(reset,("operator=","quote",("defaultValue","QChar")))
        end,found,rest=plain["inner"]
        expect(end,("operator==","c","62"))
        returned(found,("+","i","1"))
        start,reject,quoted=rest["inner"]
        expect(start,("operator==","c","60"))
        returned(reject,none)
        expect(quoted["inner"][0],("quoted",("c.unicode",)))
        expect(quoted["inner"][1],("operator=","quote","c"))
    forward(loop,"from","text",check)
    returned(miss,none)
    loop,miss=m["literal"]
    def raw(read,done,cut):
        expect(init(read,"tail"),("text.sliced","i"))
        checked(early(done,("+","i",("closing.size",)))==("prefix","tail","closing"),"first complete raw end")
        checked(early(cut,none)==("prefix","tail","opening"),"another raw owner")
    forward(loop,("opening.size",),"text",raw)
    returned(miss,none)


def owners(m):
    *raw,nonletter,begin,loop,edge,attributes_,invalid,css,finish=m["extent"]
    branches=[]
    for branch in raw:
        test,answer=branch["inner"]
        opening,closing=literals(answer)
        checked(literals(test)==[opening] and opening.startswith('u"<') and closing.endswith('>"'),"raw pair")
        keyword(test,"prefix","text",opening[2:-1])
        op,value,_,_=strip(unique(answer["inner"]))["inner"]
        expect(op,"literal")
        expect(value,"text")
        branches.append(f' if starts {opening[1:]} folded then literal {opening[1:]} {closing[1:]} folded else')
    none=("-","1")
    size=("text.size",)
    checked(early(nonletter,none)==("||",("<",size,"2"),("!",("alpha",char("text","1")))),"tag head")
    expect(init(begin,"i"),"2")
    expect(loop["inner"][0],("&&",("<","i",size),("nameUnit",char("text","i"))))
    expect(loop["inner"][1],("++","i"))
    checked(early(edge,none)==("||",("==","i",size),("!",("tagEdge",False,char("text","i")))),"complete name")
    expect(init(attributes_,"stop"),("attributes","text","i"))
    checked(early(invalid,none)==("<","stop","0"),"matched attributes")
    test,body=css["inner"]
    checked(test.get("opcode")=="&&","complete style name")
    expect(test["inner"][0],("==","i","6"))
    keyword(test["inner"][1],"prefix","text","<style")
    close,found=body["inner"]
    expect(init(close,"close"),((("construct","StyleBoundary","text"),"close"),"stop"))
    checked(early(found,"close.past")==("close.hasMatch",),"stylesheet extension")
    returned(finish,"stop")
    return "\n".join(branches)


def projection(m):
    gate,copy,loop,finish=m["apply"]
    def missing(c): return ("!",("text.contains",c,"default"))
    checked(early(gate,"text")==("||",missing("60"),("&&",missing("36"),missing("92"))),"projection fast return")
    expect(init(copy,"original"),"text")
    start,_,cond,_,body=loop["inner"]
    expect(init(start,"i"),"0")
    expect(cond,("<","i",("original.size",)))
    read,tag,escape,advance=body["inner"]
    expect(init(read,"c"),("operator[]","original","i"))
    expect(tag["inner"][0],("operator==","c","60"))
    width,complete=tag["inner"][1]["inner"]
    expect(init(width,"n"),("extent",((("construct","QStringView","original"),"sliced"),"i")))
    expect(complete["inner"][0],(">","n","0"))
    past,visit,skip=complete["inner"][1]["inner"]
    expect(init(past,"stop"),("+","i","n"))
    _,_,cond,step,mask=visit["inner"]
    expect(cond,("<","i","stop"))
    expect(step,("++","i"))
    expect(mask["inner"][0],("ink",char("original","i")))
    expect(mask["inner"][1],("operator=",("operator[]","text","i"),"120"))
    checked(skip["kind"]=="ContinueStmt","resume at exclusive endpoint")
    nxt=("+","i","1")
    expect(escape["inner"][0],("&&",("<",nxt,("original.size",)),
           ("quotesNext",("c.unicode",),char("original",nxt))))
    expect(escape["inner"][1],("++","i"))
    expect(advance,("++","i"))
    returned(finish,"text")


def lower(m):
    prefix(m)
    stylesheet(m)
    attributes(m)
    projection(m)
    return program.replace('@RAW@',owners(m))


program='''From Corelib Require Import Lists.ListDef.
Require Import EditRender MathKernel MathProgram ScopeNative SourceLex SourceMarkup.
Require HtmlKernel.
Open Scope md_scope.

Definition literal (a z s:Text) :=
 match rawEnd a z (skipn (length a) s) with
 | None=>None | Some n=>Some (length a+n+length z) end.
Definition extended (s:Text) stop :=
 match sheetEnd (Plain [] 0) (lowerText (skipn stop s)) with
 | None=>stop | Some (k,w)=>stop+(k+w) end.
Definition element (s:Text) :=
 let name:=skipn 1 s in
 let part:=dropWhile HtmlKernel.nameUnit name in
 let i:=length s-length part in
 if andb (headIs HtmlKernel.alpha name) (headIs (HtmlKernel.tagEdge false) part) then
   match findUnquoted 62 0 part with
   | None=>None
   | Some n=>let stop:=i+S n in
     Some (if andb (Nat.eqb i 6) (starts "<style" (lowerText s)) then extended s stop else stop)
   end
 else None.
Definition extent (s:Text) :=
 let folded:=lowerText s in
@RAW@
 element s.
Definition decision c t :=
 if Nat.eqb c 60 then
   match extent (c::t) with Some (S k)=>(true,k) | _=>(false,0) end
 else (false,if andb (negb (isEmpty t)) (quotesNext c (peek t)) then 1 else 0).
Fixpoint flags fuel (s:Text) :=
 match s,fuel with
 | [],_=>[] | _,0=>map (fun _=>false) s
 | c::t,S n=>let '(mask,k):=decision c t in
   mask::map (fun _=>mask) (firstn k t)++flags n (skipn k t)
 end.
Definition regions s:=flags (length s) s.
Definition bypass s:=orb (negb (any (Nat.eqb 60) s))
   (andb (negb (any (Nat.eqb 36) s)) (negb (any (Nat.eqb 92) s))).
Definition atOffset (bits:list bool) i :=
 match skipn i bits with []=>false | b::_=>b end.
Definition htmlAt s i := if bypass s then false else atOffset (regions s) i.
Definition masked b c := if andb b (HtmlKernel.ink c) then 120 else c.
Fixpoint coat (s:Text) (bits:list bool) :=
 match s,bits with
 | c::t,b::rest=>masked b c::coat t rest
 | _,_=>s end.
Definition applyMask s := if bypass s then s else coat s (regions s).
'''
