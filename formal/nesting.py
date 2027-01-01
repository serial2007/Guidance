"""Lower the nested emphasis writer. The outer latch masks only strike.
Plain run text is quoted once, and quoted code is never re-escaped."""
if __package__:
    from .frames import methods,init,expect,early,returned,checked,expr,strip
    from .viewport import editor_declaration,unique,walk
else:
    from frames import methods,init,expect,early,returned,checked,expr,strip
    from viewport import editor_declaration,unique,walk


def extract_nesting():
    m=methods("document/markdownwriter.cpp","Markdown::(anonymous namespace)::InlineWriter",dict(flush=0))
    m['nestedEmphasis']=editor_declaration('../document/markdown.h','Markdown::nestedEmphasis','FunctionDecl',
                                         'nestedEmphasis',definition=True)['inner'][-1]['inner']
    m['literal']=editor_declaration('../document/markdownwriter.cpp','Markdown::(anonymous namespace)::literal',
                                   'FunctionDecl','literal',definition=True)['inner'][-1]['inner']
    return lower(m)


def lower(m):
    plain=m["literal"][4]["inner"][-1]["inner"]
    for node,c in zip(plain[5:7],("91","93"),strict=True):
        cond,code=node["inner"]
        expect(cond,("operator==","ch",c))
        emit,skip=code["inner"]
        checked(skip["kind"]=="ContinueStmt" and unique(n for n in walk(emit) if n["kind"]=="StringLiteral")["value"]
                =='"&#'+c+';"',"one quoted bracket")
    encode,call=m["flush"][2]["inner"][2]["inner"]
    test,rewrite,store=encode["inner"][-1]["inner"]
    expect(test["inner"][0],"run.quoted")
    checked(test["inner"][1]["kind"]=="ContinueStmt","quoted code")
    expect(rewrite,("operator=","run.text",("encode","run.text")))
    expect(store,("=","run.quoted",True))
    expect(call,("appendRun",("this.output",),("nestedEmphasis","this.runs","0",("this.runs.size",),"default")))
    init_,outer,done=m["nestedEmphasis"]
    expect(init(init_,"result"),("defaultValue","QString"))
    expect(outer["inner"][0],("<","first","stop"))
    style,end,_,branch,guard,emit,step=outer["inner"][1]["inner"]
    field=lambda index:(("operator[]","runs",index),"style")
    expect(init(style,"style"),("&",field("first"),("~","outer")))
    expect(init(end,"last"),("+","first","1"))
    test,deleted,stars=branch["inner"]
    expect(test,("&","style","Strike"))
    more,wrap=deleted["inner"]
    equal,iterate,mark=stars["inner"]
    for node,key in ((more,("&",field("last"),"Strike")),(equal,("==",("&",field("last"),("~","outer")),"style"))):
        expect(node["inner"][0],("&&",("<","last","stop"),key))
        expect(node["inner"][1],("++","last"))
    expect(wrap,("operator=","part",("wrapEmphasis",("nestedEmphasis","runs","first","last","Strike"),False,False,True)))
    first,_,stop,next_,body=iterate["inner"]
    expect(init(first,"i"),"first")
    expect(stop,("<","i","last"))
    expect(next_,("++","i"))
    value,sep,append=body["inner"]
    expect(init(value,"payload"),(("operator[]","runs","i"),"text"))
    expect(sep["inner"][0],("joins","part","payload"))
    expect(append,("operator+=","part","payload"))
    expect(mark,("operator=","part",("wrapEmphasis","part",("&","style","Bold"),("&","style","Italic"),False)))
    edge=lambda c:("&&",("result.endsWith",c,"default"),("part.startsWith",c,"default"))
    expect(guard["inner"][0],("||",("||",edge("42"),edge("126")),("joins","result","part")))
    for node in (guard,sep):
        checked(unique(n for n in walk(node["inner"][1]) if n["kind"]=="StringLiteral")["value"]=='"<!---->"',
                "zero-width separator")
    expect(emit,("operator+=","result","part"))
    expect(step,("=","first","last"))
    returned(done,"result")
    return program


program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender SourceLex AuthoringProgram EmphasisProgram CodeSpanProgram CodeStream.
Record Piece:=piece {face:Marks; text:Text; quoted:bool}.
Definition payload p:=if quoted p then text p else writeLabel (text p).
Definition masked (outer:bool) m:=marks (bold m) (italic m) (andb (negb outer) (strike m)).
Definition compatible outer p q :=
 let m:=masked outer (face p) in
 if strike m then strike (face q)
 else Nat.eqb (bits m) (bits (masked outer (face q))).
Fixpoint extend outer p tail :=
 match tail with []=>([],[]) | q::rest=>
   if compatible outer p q then
      let '(l,r):=extend outer p rest in (q::l,r)
   else ([],tail) end.
Fixpoint groups outer fuel xs :=
 match fuel,xs with
 | 0,_ | _,[]=>[]
 | S n,p::t=>let '(l,r):=extend outer p t in (p::l)::groups outer n r end.
Fixpoint codeJoin (s:Text) (ps:list Piece):=
 match ps with []=>s | p::t=>codeJoin (stitch s (payload p)) t end.
Definition collides c a b:=andb (headIs (Nat.eqb c) (reverseText a)) (headIs (Nat.eqb c) b).
Definition needsEdge a b:=orb (orb (collides 42 a b) (collides 126 a b)) (joins a b).
Definition append a b:=a++(if needsEdge a b then separator else [])++b.
Fixpoint combine (render:list Piece->Text) (s:Text) gs:=
 match gs with []=>s|h::t=>combine render (append s (render h)) t end.
Definition decorate m x:=
 let mid:=trim x in
 if isEmpty mid then x else
 let l:=length x-length (leftTrim x) in
 firstn l x++wrap m mid++skipn (l+length mid) x.
Definition inner xs:=match xs with []=>[] | p::_=>decorate (masked true (face p)) (codeJoin [] xs) end.
Definition outerGroup xs:=match xs with []=>[] | p::_=>
 if strike (face p) then decorate (marks false false true) (combine inner [] (groups true (length xs) xs))
 else inner xs end.
Definition encoded ps:=combine outerGroup [] (groups false (length ps) ps).
"""
