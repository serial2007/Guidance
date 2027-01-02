"""The reserve loop is a histogram on input code units, not a uniqueness
oracle on a document that no longer exists after parser normalization."""
if __package__:
    from .frames import methods,expect,init,returned,expr,checked,strip,unique
    from .viewport import editor_declaration,walk
else:
    from frames import methods,expect,init,returned,expr,checked,strip,unique
    from viewport import editor_declaration,walk


def extract_token():
    m=methods('document/markuptoken.h','Markdown::MarkupToken',dict(include=1,finish=0,observe=1,token=0,reserve=2))
    m.update(methods("document/markdownreader.cpp","Markdown::SourceLines",dict(protect=2)))
    for name,src,ns in [("read","markdownreader.cpp","Markdown"),("maskMarkdown","formulasource.h","Formula"),("toHtml","ruby.cpp","Ruby")]:
        m[name]=editor_declaration("../document/"+src,ns+"::"+name,"FunctionDecl",name,definition=True)["inner"][-1]["inner"]
    definition=editor_declaration("../document/markuptoken.h","Markdown::MarkupToken","CXXRecordDecl","MarkupToken")
    width=unique(x for x in definition["inner"] if x.get("name")=="width")
    capacity=int(expr(width["inner"][-1]))
    enum=unique(x for x in definition["inner"] if x.get("name")=="Role")
    bands=[int(unique(y for y in walk(x) if y["kind"]=="IntegerLiteral")["value"]) for x in enum["inner"]]
    checked(capacity>0 and all(0xe000<=a and a+capacity<=0xf8ff for a in bands) and
            all(a+capacity<b for a,b in zip(bands,bands[1:])),"disjoint private-use alphabets")
    return lower(m)+f"Definition nativeSlots:= {capacity}.\n"


def lower(m):
    loop=unique(m["include"])["inner"]
    expect(loop[1]["inner"][0]["inner"][-1],"text")
    index,guard=loop[-1]["inner"]
    expect(init(index,"slot"),("-",("c.unicode",),"this.base"))
    expect(guard["inner"][0],("&&",(">=","slot","0"),("<","slot","width")))
    count=lambda i:("operator[]","this.counts",i)
    expect(guard["inner"][1],("++",count("slot")))
    seed,loop,emit=m["finish"]
    expect(init(seed,"chosen"),"0")
    first,_,test,step,update=loop["inner"]
    expect(init(first,"i"),"1")
    expect(test,("<","i","width"))
    expect(step,("++","i"))
    expect(update["inner"][0],("<",count("i"),count("chosen")))
    expect(update["inner"][1],("=","chosen","i"))
    stop=lambda base:("construct","QChar",("+",base,"width"))
    returned(emit,("operator+",("rect",("+",count("chosen"),"1"),
             ("construct","QChar",("+","this.base","chosen"))),stop("this.base")))
    returned(m["token"][0],("this.finish",))
    raw,escaped=m["observe"]
    expect(raw,("this.include","source"))
    expect(escaped["inner"][1],("this.include",("decodeEntities","source")))
    role,fast,build,inputs,done=m["reserve"]
    expect(init(role,"first"),("construct","int","role"))
    test,ret=fast["inner"]
    checked(test.get("opcode")=="&&" and test["inner"][1].get("opcode")=="!","absence of literal and numeric references")
    expect(test["inner"][0],("!",("source.contains",("construct","QChar","first"),"default")))
    expect(escaped["inner"][0],("source.contains","38","default"))
    expect(test["inner"][1],("!",("source.contains","38","default")))
    returned(ret,("operator+",("rect","1",("construct","QChar","first")),stop("first")))
    expect(init(build,"result"),"role")
    expect(inputs,("result.observe","source"))
    returned(done,("result.token",))
    protection=m["protect"]
    copy,prior,next_,lead,token,tail,save,move=protection[8]["inner"][-1]["inner"]
    expect(init(prior,"before"),("separate","range.cell",("&&",(">=","range.first","2"),
           ("operator!=",("source.at",("-","range.first","2")),"10"))))
    expect(init(next_,"after"),("separate","range.cell",("&&",("<",("+","range.end","1"),("source.size",)),
           ("operator!=",("source.at",("+","range.end","1")),"10"))))
    expect(m["protect"][5],("operator=","this.marker",("reserve","Repair","source")))
    index=unique(i for i,n in enumerate(m["read"]) if n.get("kind")=="DeclStmt" and
                 n["inner"][0].get("name")=="styles")
    expect(init(m["read"][index],"styles"),("extract","source"))
    expect(init(m["read"][index+1],"marker"),("reserve","Inline","source"))
    mask=m["maskMarkdown"]
    expect(init(mask[1],"tokenPrefix"),("reserve","Math","source"))
    expect(mask[2]["inner"][1],("operator=",("*","tokenPrefixOut"),"tokenPrefix"))
    expect(mask[-3]["inner"][1]["inner"][-1],("operator+=","out",("formulaPlaceholder","index","tokenPrefix")))
    html=m["toHtml"][1:]
    expect(init(html[7],"reserve"),"RubyHtml")
    expect(html[8],("reserve.observe",("doc.toRawText",)))
    expect(html[9],("reserve.observe",("operator()","exportHtml","doc")))
    expect(init(html[10],"marker"),("reserve.token",))
    return program


program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender Native SourceLex FenceLexer.
Definition tally c s:=countIf (Nat.eqb c) s.
Fixpoint minimum (hist:nat->nat) i fuel best :=
 match fuel with
 | 0=>best
 | S k=>minimum hist (S i) k (if Nat.ltb (hist i) (hist best) then i else best)
 end.
Definition choose base remaining observed:=
 minimum (fun j=>tally (base+j) observed) 1 remaining 0.
Definition make c final n:=copies (S n) c++[final].
Definition reserve base remaining raw decoded (entity:bool):=
 let final:=base+S remaining in
 if andb (negb (any (Nat.eqb base) raw)) (negb entity) then make base final 0
 else let observed:=raw++if entity then decoded else [] in
      let c:=base+choose base remaining observed in make c final (tally c observed).
"""


program+="""
Require ScopeProgram.
(* Relative distance from the preceding end is recovered in the actual
   copied coordinate system. rowColumns is zero for individual fields. *)
Record Range := range { first:nat; past:nat; field:bool; rowColumns:nat; indent:nat }.
Definition before (s:Text) r :=
 ScopeProgram.separate (field r)
    (andb (Nat.leb 2 (first r)) (negb (Nat.eqb (get s (first r-2)) 10))).
Definition after (s:Text) r :=
 ScopeProgram.separate (field r)
    (andb (Nat.ltb (past r+1) (length s)) (negb (Nat.eqb (get s (past r+1)) 10))).
Definition rawRow s r:=selected s (first r) (past r-first r).
Definition wing s copied r :=
 selected s copied (first r-copied)++
 (if andb (before s r) (Nat.ltb (copied+1) (first r)) then [10] else [])++
 match rowColumns r with 0=>[]|_=> firstn (indent r) (rawRow s r)++[124] end.
Definition closing s r:=copies (rowColumns r) 124++if after s r then [10] else [].
Fixpoint mask token s copied rs:Text:=
 match rs with []=>skipn copied s | r::rest=>
 wing s copied r++token++closing s r++mask token s (past r) rest end.
Definition remember s r:=(rawRow s r,before s r,after s r,rowColumns r).
Definition savedRows s rs:=map (remember s) rs.
Fixpoint pass at_ rs:=
 match rs with []=>[]|r::t=>if Nat.ltb (past r) at_ then pass at_ t else rs end.
Definition blocked at_ pending:=
 match pending with []=>false |r::_=>Nat.leb (first r) at_ end.
Fixpoint foldTags (rs:list Range) (points:list nat) (s:Text):Text:=
 match points with []=>s|p::ps=>let live:=pass p rs in
 foldTags live ps (if blocked p live then s else splice s p 1 [32]) end.
"""
