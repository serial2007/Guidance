"""Lower paragraph-local mark slots, both edge operations and the
ordered insertion loop. Qt classifications and regex matches are
observations. Their widths never come from the rendered text."""
import json
if __package__:
    from .frames import methods,init,expect,early,returned,expr,checked,unique
    from .viewport import editor_declaration,walk
else:
    from frames import methods,init,expect,early,returned,expr,checked,unique
    from viewport import editor_declaration,walk


def extract_boundaries():
    m=methods("document/markdownreader.cpp","Markdown::InlineBoundaries",dict(scan=1,apply=0))
    m["numericRange"]=editor_declaration("../document/markdown.h","Markdown::numericRange","FunctionDecl",
                            "numericRange",definition=True)["inner"][-1]["inner"]
    notice=methods("document/inlinescope.h","Markdown::InlineRows",dict(text=3))["text"]
    expect(init(notice[19],"part"),("this.bytes.sliced","point",("qMin",("construct","qsizetype","count"),("-","end","point"))))
    expect(notice[21],("target.literal","part"))
    return lower(m)


def texts(n):
    return [json.loads(a["value"].removeprefix("u")) for a in walk(n) if a.get("kind")=="StringLiteral"]


def lower(m):
    front=((("mark.front",),"unicode"),)
    returned(unique(m["numericRange"]),("&&",("!",("mark.isEmpty",)),
             ("numeric",front,("mark.size",),"leftDigit","rightDigit")))
    regex,slots,_,_,_,marks,empty,order,loop=m["scan"]
    checked(init(slots,"opening").get("kind")=="InitListExpr","fresh state")
    mark,deny,start,bounds,end,word,strike,index,around,number,pair=marks["inner"][-1]["inner"]
    expect(init(mark,"mark"),("m.capturedView","2"))
    expect(deny["inner"][0],("||",("mark.isEmpty",),("!",("accepts",front,("mark.size",)))))
    checked(deny["inner"][1]["kind"]=="ContinueStmt" and texts(index)==["*_~"] and texts(strike)==["~~"],"four widths in three slots")
    expect(init(word,"wordBoundary"),("operator!=",("mark.front",),"42"))
    expect(init(start,"start"),("m.capturedStart","2"))
    expect(bounds["inner"][0],("||",("<","start","0"),("!",("fits","start",("mark.size",),("line.size",)))))
    checked(bounds["inner"][1]["kind"]=="ContinueStmt","reject an out-of-owner range")
    expect(init(end,"end"),("+","start",("mark.size",)))
    expect(number["inner"][0],("numericRange","mark",("prev.isDigit",),("next.isDigit",)))
    put,next_=number["inner"][1]["inner"]
    checked(texts(put)==[chr(92)] and next_["kind"]=="ContinueStmt","numeric tilde only")
    close,body,otherwise=pair["inner"]
    expect(close,("closing",("!=","open","0"),("prev.isSpace",),
           ("&&","open",(">","start",("+",("-","open","1"),("mark.size",))))))
    left,right,reset=body["inner"][-3:]
    for n,a,b,c,first in ((left,"left","first","38",True),(right,"next","prev","59",False)):
        edge=("operator==",b,c)
        expect(n["inner"][0],("edge",("operator()","adjacent",a),(b+".isPunct",),(b+".isSymbol",),
            "wordBoundary",edge,(a+".isSpace",),(a+".isPunct",),("&&",edge,("operator()","entityEdge",first))))
        checked(texts(n["inner"][1])==["<!---->"],"invisible punctuation")
    expect(reset,("=","open","0"))
    expect(otherwise["inner"][0],("opening",("next.isSpace",),"wordBoundary","strike",
                                  ("prev.isLetterOrNumber",),("operator()","han","prev")))
    expect(otherwise["inner"][1]["inner"][0],("=","open",("+","start","1")))
    checked(early(empty,None)==("boundaries.isEmpty",),"empty insertions")
    expect(order,("sort",("boundaries.begin",),("boundaries.end",)))
    cut,raw,extra,advance=loop["inner"][-1]["inner"]
    expect(init(cut,"cut"),("+",("-",("line.data",),("this.source.constData",)),"pos"))
    expect(raw,("operator+=","this.parsed",((("construct","QStringView","this.source"),"mid"),
           "this.copied",("-","cut","this.copied"))))
    expect(extra,("operator+=","this.parsed","insertion"))
    expect(advance,("=","this.copied","cut"))
    f=m["apply"]
    step,skip,nextTable,ordinary,divider,fields=f[5]["inner"][-1]["inner"]
    expect(step,("++","row"))
    expect(ordinary["inner"][1]["inner"][0],("this.scan","line"))
    expect(divider["inner"][0],("==","row",("+",(("tables.at","table"),"first"),"1")))
    expect(fields["inner"][1]["inner"][0]["inner"][-1],("fields",("line.toString",),(("tables.at","table"),"columns")))
    take,part=fields["inner"][-1]["inner"]
    expect(take,("&&",("!",("part.literal",)),("<","part.first","part.stop")))
    expect(part,("this.scan",("line.sliced","part.first",("-","part.stop","part.first"))))
    returned(f[6],("if","this.copied",("operator+","this.parsed",("this.source.mid","this.copied","default")),"this.source"))
    return program


program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender BoundaryKernel.
Record Mark:=mark { unit:nat; width:nat; start:nat;
 leftDigit:bool;rightDigit:bool;prevSpace:bool;nextSpace:bool;prevWord:bool;han:bool;
 atLeft:nat->bool;atRight:nat->bool }.
Definition Slots:=nat->nat->option nat.
Definition fresh:Slots:=fun _ _=>None.
Definition update (s:Slots) m v:Slots:=fun c n=>
 if andb (Nat.eqb c (unit m)) (Nat.eqb n (width m)) then v else s c n.
Inductive Extra:=Slash|Comment.
Definition insert (e:Extra):Text:=match e with Slash=>[92]|Comment=>60::33::45::45::45::45::[62] end.
Definition Action:Type:=(nat*Extra)%type.
Definition beginMark s m:=
 let word:=negb (Nat.eqb (unit m) 42) in
 let strike:=andb (Nat.eqb (unit m) 126) (Nat.eqb (width m) 2) in
 if opening (nextSpace m) word strike (prevWord m) (han m)
 then update s m (Some (start m)) else s.
Definition visit size (s:Slots) m : Slots*list Action:=
 if andb (accepts (unit m) (width m)) (fits (start m) (width m) size) then
 if numeric (unit m) (width m) (leftDigit m) (rightDigit m) then (s,[(start m,Slash)]) else
 match s (unit m) (width m) with
 | None=>(beginMark s m,[])
 | Some a=>if closing true (prevSpace m) (Nat.ltb (a+width m) (start m)) then
   (update s m None,(if atLeft m a then [(a,Comment)] else [])++
             (if atRight m a then [(start m+width m,Comment)] else []))
   else (beginMark s m,[]) end
 else (s,[]).
Fixpoint collect size s marks:list Action:=match marks with []=>[]|m::t=>
 let '(next,extra):=visit size s m in extra++collect size next t end.
Fixpoint weave (s:Text) copied (actions:list Action):Text:=
 match actions with []=>skipn copied s | (cut,e)::tail=>
 selected s copied (cut-copied)++insert e++weave s cut tail end.
"""

program+="""
Definition literalPart bytes point count end_:=
 selected bytes point (Nat.min count (end_-point)).
"""
