"""WebMarkup::fields and rewrite over untrusted clipboard tags."""
if __package__:
    from .frames import methods,expect,init,returned,early
    from .viewport import unique,checked,expr,strip,walk
else:
    from frames import methods,expect,init,returned,early
    from viewport import unique,checked,expr,strip,walk


def extract_web():
    return lower(methods("document/webmarkup.h","Markdown::WebMarkup",
           dict(equal=2,space=2,fields=2,image=2,rewrite=5,project=3)))


def lower(m):
    returned(unique(m["equal"]),("&&",("==",("name.size",),("literal.size",)),("prefix","name","literal")))
    unit=("operator[]","s","i")
    char=((unit,"unicode"),)
    valid=("<","i",("s.size",))
    end=("==","i",("s.size",))
    def loop(n,condition):
        expect(n["inner"][0],("&&",valid,condition))
        expect(n["inner"][1],("++","i"))
    loop(unique(m["space"]),("white",char))
    _,scan,done=m["fields"]
    expect(scan["inner"][0],valid)
    (space,stop,first,name,advance,key,whitespace,equal,inc,pad,stop_,quoted,quote,begin,
     from_,value,last,finish,append)=scan["inner"][1]["inner"]
    for node in [space,whitespace,pad]: expect(node,("space","s","i"))
    expect(stop["inner"][0],("||",end,("operator==",unit,"62")))
    expect(init(first,"first"),"i")
    loop(name,("nameUnit",char))
    expect(advance["inner"][0],("==","first","i"))
    step,skip=advance["inner"][1]["inner"]
    expect(step,("++","i"))
    expect(init(key,"key"),("s.sliced","first",("-","i","first")))
    expect(equal["inner"][0],("||",end,("operator!=",unit,"61")))
    expect(inc,("++","i"))
    expect(stop_["inner"][0],end)
    expect(init(quoted,"quoted"),("quoted",char))
    expect(init(quote,"quote"),unit)
    for node in [begin,finish]:
        expect(node["inner"][0],"quoted")
        expect(node["inner"][1],("++","i"))
    expect(init(from_,"from"),"i")
    test,string,raw=value["inner"]
    expect(test,"quoted")
    body,reject=string["inner"]
    loop(body,("operator!=",unit,"quote"))
    expect(reject["inner"][0],end)
    loop(unique(raw["inner"]),("!",("rawEnd",char,("white",char))))
    checked(all(n["inner"][1]["kind"]=="BreakStmt" for n in (stop,stop_,reject)) and
            equal["inner"][1]["kind"]==skip["kind"]=="ContinueStmt","consume complete fields")
    expect(init(last,"past"),"i")
    expect(append,("result.append",("fields","first","from","past","i","key")))
    returned(done,"result")
    _,start,loop_,tail,done=m["rewrite"]
    expect(init(start,"copied"),"0")
    expect(loop_["inner"][1]["inner"][0]["inner"][-1],("fields","tag","start"))
    action,skip,guard,branch=loop_["inner"][-1]["inner"]
    op,a,b,c,cell,span,style=init(action,"action")["inner"]
    checked(list(map(expr,(op,a,b,c,cell)))==["choose",("==","mode","Cells"),("==","mode","Strip"),
              ("==","mode","Scale"),"cell"],"attribute selection")
    checked(span.get("opcode")=="||","both table span attributes")
    for n,key in zip(span["inner"]+[style],("colspan","rowspan","style")):
        call,member,word=strip(n)["inner"]
        expect(call,"equal")
        expect(member,"a.key")
        checked(unique(v["value"] for v in walk(word) if v.get("kind")=="StringLiteral")=='u"'+key+'"',"field name")
    expect(skip["inner"][0],("==","action","Copy"))
    checked(skip["inner"][1]["kind"]=="ContinueStmt","other attributes remain untouched")
    checked(early(guard,("tag.toString",))==("||",("<","a.first","copied"),
             ("!",("content","a.first","a.from","a.past","a.end",("tag.size",)))),"authorized ordered part")
    test,cell,other=branch["inner"]
    expect(test,("==","action","Independent"))
    test,remove,scale=other["inner"]
    expect(test,("==","action","Strip"))
    for node,limit,after in [(cell,"a.first",("+","a.first","1")),(remove,"a.first","a.end"),
                            (scale,"a.from","a.past")]:
        expect(node["inner"][0],("operator+=","result",("tag.sliced","copied",("-",limit,"copied"))))
        expect(node["inner"][-1],("=","copied",after))
    expect(cell["inner"][1],("operator+=","result","120"))
    expect(scale["inner"][1],("operator+=","result",("operator()","scale",
           ("tag.sliced","a.from",("-","a.past","a.from")))))
    expect(tail,("operator+=","result",("tag.sliced","copied")))
    returned(done,"result")
    return program


program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender SourceLex WebKernel.
Require HtmlKernel.
Open Scope md_scope.
Record Attribute:=attr {first:nat; beginValue:nat; pastValue:nat; stop:nat; key:Text}.
Definition name c:=HtmlKernel.nameUnit c.
Definition until c x:=negb (Nat.eqb x c).
Definition nonspace c:=negb (rawEnd c (HtmlKernel.white c)).
Fixpoint fields fuel size (s:Text) :=
 match fuel with
 | 0=>[]
 | S k=>
  let t:=leftTrim s in let a:=size-length t in
  match t with
  | []=>[]
  | c::rest=>
   if Nat.eqb c 62 then [] else if negb (name c) then fields k size rest else
   let label:=prefixWhile name t in
   let after:=leftTrim (dropWhile name t) in
   match after with
   | []=>[]
   | x::tail=>if negb (Nat.eqb x 61) then fields k size after else
    let value:=leftTrim tail in
    match value with
    | []=>[]
    | v::vs=>
     let q:=quoted v in let body:=if q then vs else value in
     let more:=dropWhile (if q then until v else nonspace) body in
     if andb q (isEmpty more) then [] else
     let next:=if q then skipn 1 more else more in
     attr a (size-length body) (size-length more) (size-length next) label::fields k size next
    end
   end
  end
 end.
Definition action cells strip scale cell a :=
 let token:=lowerText (key a) in
 choose cells strip scale cell (orb (same token "colspan") (same token "rowspan")) (same token "style").
Definition cut (scale:Text->Text) tag a mode :=
 match mode with
 | Copy=>None
 | Independent=>Some (first a,S (first a),[120])
 | Strip=>Some (first a,stop a,[])
 | Scale=>Some (beginValue a,pastValue a,scale (selected tag (beginValue a) (pastValue a-beginValue a)))
 end.
Fixpoint rewrite tag cells strip scaling cell scale copied attrs :=
 match attrs with
 | []=>Some (skipn copied tag)
 | a::t=>
   match cut scale tag a (action cells strip scaling cell a) with
   | None=>rewrite tag cells strip scaling cell scale copied t
   | Some (lo,hi,value)=>
     if andb (Nat.leb copied (first a))
       (content (first a) (beginValue a) (pastValue a) (stop a) (length tag))
     then match rewrite tag cells strip scaling cell scale hi t with
          | Some rest=>Some (selected tag copied (lo-copied)++value++rest)
          | None=>None end
     else None end
 end.
Definition render tag start cells strip scaling cell scale :=
 match rewrite tag cells strip scaling cell scale 0 (fields (length tag) (length tag) (skipn start tag)) with
 | None=>tag|Some out=>out end.
"""
