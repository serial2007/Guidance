"""Lower the Location::close loop and CursorMap's UTF-16 interval operations."""
if __package__:
    from .frames import methods, checked, expect, init, early, returned, expr, lower, strip
else:
    from frames import methods, checked, expect, init, early, returned, expr, lower, strip


def loop(body):
    _,html,target,opening,closing,invalid,depth,quote,escaped,scan,fail=body
    expect(init(html,"html"),("==","syntax","Tag"))
    expect(init(target,"target"),("==","syntax","Target"))
    expect(init(opening,"opening"),("if","html","60",("if","target","40","91")))
    expect(init(closing,"closing"),("if","html","62",("if","target","41","93")))
    checked(early(invalid,("-","1"))==("||",("||",("<","first","0"),(">=","first",("text.size",))),
            ("operator!=",("text.at","first"),"opening")),"must start at a real opener")
    expect(init(depth,"depth"),"0")
    expect(init(quote,"quote"),"0")
    expect(init(escaped,"escaped"),False)
    returned(fail,("-","1"))
    start,empty,bound,advance,iteration=scan["inner"]
    checked(scan["kind"]=="ForStmt" and not empty,"unit scan")
    expect(init(start,"i"),("+","first","1"))
    expect(bound,("<","i",("text.size",)))
    expect(advance,("++","i"))
    unit,barrier,edge,angle,quotes,act,escape,dispatch=iteration["inner"]
    expect(init(unit,"unit"),((("text.at","i"),"unicode"),))
    flags={"target":"target","html":"html","depth":"(negb (Nat.eqb depth 0))",
           ("==","i",("+","first","1")):"initial",
           ((("text.at",("-","i","1")),"isSpace"),):"(white previous)",
           "edge":"edge", **{("==","unit",x):f"(Nat.eqb u {x})" for x in ("34","39","60")}}
    barrier_term=lower(early(barrier,("-","1")),{
        ("==","unit","10"):"(Nat.eqb u 10)",
        ("operator==",("text.at",("-","i","1")),"10"):"(Nat.eqb (previous st) 10)",
        "html":"(isTag k)","quote":"(negb (Nat.eqb (quote st) 0))",
        ("==","unit","60"):"(Nat.eqb u 60)"})
    edge_term=lower(expr(init(edge,"edge")),flags)
    angle_term=lower(expr(init(angle,"angled")),flags)
    quotes_term=lower(expr(init(quotes,"quoted")),flags)
    expect(init(act,"action"),("step","unit","opening","closing","depth","quote","escaped",
           ("!","html"),("||","angled","quoted"),("!","html")))
    expect(escape,("=","escaped",("==","action","Escape")))
    selector,cases=dispatch["inner"]
    expect(selector,"action")
    finish,push,b1,pop,b2,enter,b3,leave,b4,skip=cases["inner"]
    def case(node,name):
        key,stmt=node["inner"]
        checked(node["kind"]=="CaseStmt" and key["kind"]=="ConstantExpr",name)
        expect(key["inner"][0],name)
        return stmt
    returned(case(finish,"Finish"),"i")
    expect(case(push,"Push"),("++","depth"))
    expect(case(pop,"Pop"),("--","depth"))
    expect(case(enter,"Quote"),("=","quote",("if","angled","62","unit")))
    expect(case(leave,"Unquote"),("=","quote","0"))
    b5=case(case(skip,"Skip"),"Escape")
    checked(all(b["kind"]=="BreakStmt" for b in [b1,b2,b3,b4,b5]),"switch fallthrough")
    return f"""From Corelib Require Import Lists.ListDef.
Require Import EditRender SourceLex LocationProgram.
Inductive Syntax := Label | Target | Tag.
Definition isTag k := match k with Tag=>true | _=>false end.
Definition isTarget k := match k with Target=>true | _=>false end.
Definition opener k := if isTag k then 60 else if isTarget k then 40 else 91.
Definition closer k := if isTag k then 62 else if isTarget k then 41 else 93.
Record State := state {{ depth:nat; quote:nat; escaped:bool; initial:bool; previous:nat }}.
Definition start := state 0 0 false true 0.
Definition quotes k st u :=
  let html:=isTag k in let target:=isTarget k in
  let depth:=depth st in let initial:=initial st in let previous:=previous st in
  let edge:={edge_term} in
  let angled:={angle_term} in
  let quoted:={quotes_term} in (angled,quoted).
Definition transition k st u :=
  let '(angled,quoted):=quotes k st u in
  let html:=isTag k in let d:=depth st in let q:=quote st in
  let next a b e:=Some (state a b e false u) in
  match step u (opener k) (closer k) d q (escaped st) (negb html)
             (orb angled quoted) (negb html) with
  | Finish=>None | Push=>next (S d) q false | Pop=>next (pred d) q false
  | Quote=>next d (if angled then 62 else u) false | Unquote=>next d 0 false
  | Skip=>next d q false | Escape=>next d q true
  end.
Definition barrier k st u := {barrier_term}.
Fixpoint locate k st pos (s:Text) :=
  match s with
  | []=>None
  | u::tail=>if barrier k st u then None else match transition k st u with
    | None=>Some pos | Some t=>locate k t (S pos) tail end
  end.
Definition close k pos (s:Text) :=
  match s with
  | []=>None
  | x::xs=>if Nat.eqb x (opener k) then locate k start (S pos) xs else None end.
"""


def mapping(m):
    add,mark,anchor=m["appendObject"]
    expect(add,("this.compounds.append",("fields","first","first",("construct","int",("lastUnit","past")))))
    expect(mark,("this.plain.append","ObjectReplacementCharacter"))
    expect(anchor,("this.sourceStart.append","first"))
    guard,columns,limits,lower_bound,carry=m["copyColumns"]
    checked(early(guard,None)==("!","count"),"empty cell")
    begin,_,end,inc,assign=columns["inner"]
    expect(init(begin,"k"),"0")
    expect(end,("<","k","count"))
    expect(inc,("++","k"))
    expect(assign,("=",("operator[]","this.sourceStart",("+","target","k")),
                   ("+","base",("from.sourceStart.at",("+","column","k")))))
    low,high=limits["inner"]
    expect(low["inner"][-1],("from.sourceStart.at","column"))
    expect(high["inner"][-1],("from.sourceStart.at",("-",("+","column","count"),"1")))
    name,a,z,point,compare=init(lower_bound,"it")["inner"]
    checked([expr(x) for x in (name,a,z,point)]==["lower_bound",("from.compounds.cbegin",),
            ("from.compounds.cend",),"low"],"anchor interval")
    returned(strip(compare)["inner"][-1]["inner"][0],("<","t.anchor","at"))
    _,_,pred,advance,append=carry["inner"]
    it=("operator->","it")
    expect(pred,("&&",("operator!=","it",("from.compounds.cend",)),("<=",(it,"anchor"),"high")))
    expect(advance,("operator++","it"))
    expect(append,("this.compounds.append",("fields",*(("+","base",(it,x)) for x in ("anchor","first","last")))))
    return """Record Token := token { anchor:nat; first:nat; last:nat }.
Definition object a z := token a a (lastUnit z).
Definition shift base t := token (base+anchor t) (base+first t) (base+last t).
Fixpoint copy base low high xs :=
  match xs with
  | []=>[]
  | t::rest=>if Nat.ltb (anchor t) low then copy base low high rest else
             if Nat.leb (anchor t) high then shift base t::copy base low high rest else []
  end.
"""


def extract_location():
    return loop(methods("document/location.h","SourceFormat::Location",{"close":3})["close"])+mapping(
        methods("document/sourceformat.h","SourceFormat::CursorMap",{"appendObject":2,"copyColumns":5}))


def writer(body):
    if __package__:
        from .viewport import walk
    else:
        from viewport import walk
    (source,display,separate,payload,fence,dollars,guard,alternate,second,
     padded,third,spaced,fourth,default)=body
    expect(init(source,"source"),("format.stringProperty","Source"))
    expect(init(display,"display"),("format.boolProperty","Display"))
    expect(init(separate,"separate"),("&&",("&&",("&&","display",("!","inCell")),
           ("!",((("construct","QTextCursor","block"),"currentTable"),))),("standaloneFormula","block")))
    expect(init(payload,"payload"),("if","separate",("operator+",("operator+","10","source"),"10"),"source"))

    def literal(n,s):
        checked([x["value"] for x in walk(n) if x.get("kind")=="StringLiteral"]==
                ['u"'+s.replace(chr(92),chr(92)*2)+'"'],"formula delimiter spelling")

    def alternatives(node,name):
        cond=init(node,name)
        checked(cond["kind"]=="ConditionalOperator","display branch")
        flag,a,b=cond["inner"]
        expect(flag,"display")
        return strip(a),strip(b)

    block,inline=alternatives(fence,"fence")
    literal(block,"$$")
    literal(inline,"$")
    expect(init(dollars,"dollars"),("operator+",("operator+","fence","payload"),"fence"))
    for node,name,pad in [(alternate,"alternate",""),(spaced,"spaced"," ")]:
        for term,a,z in zip(alternatives(node,name),"[(","])"):
            cat,head,right=term["inner"]
            plus,left,content=strip(head)["inner"]
            expect(cat,"operator+")
            expect(plus,"operator+")
            literal(left,chr(92)+a+pad)
            expect(content,"payload")
            literal(right,pad+chr(92)+z)
    expect(init(padded,"padded"),("operator+",("operator+",("operator+",("operator+",
           "fence","32"),"payload"),"32"),"fence"))
    length=("payload.size",)
    width=("fence.size",)
    offset=("construct","int",width)
    prefix=("||","display",("!",("payload.startsWith","36","default")))
    def scan(name,start,dollar,end):
        return ("==",("close",name,start,dollar,"display"),end)
    checked(early(guard,"dollars")==("&&",prefix,scan("dollars",offset,True,("+",width,length))),
            "disambiguate the opening run")
    checked(early(second,"alternate")==scan("alternate","2",False,("+","2",length)) and
            early(third,"padded")==scan("padded",offset,True,("+",("+",width,length),"2")) and
            early(fourth,"spaced")==scan("spaced","2",False,("+","4",length)),
            "first closer must be at the expected absolute offset")
    returned(default,"dollars")
    # From a known opener, an absolute match at width + length is
    # equivalent to a relative match at length. The scan includes the
    # proposed closer, since a payload may quote or overlap it.
    return """From Corelib Require Import Lists.ListDef.
Require Import EditRender MathProgram MathScope.
Definition pad (s:Text) := 32::s++[32].
Definition candidate d m s := beginToken d m++s++endToken d m.
Definition atEnd d m s :=
  match closeAt d m (s++endToken d m) with
  | None=>false | Some n=>Nat.eqb n (length s) end.
Definition usable d m s :=
  andb (orb (negb d) (orb m (negb (Nat.eqb (peek s) 36)))) (atEnd d m s).
Definition choose m s :=
  if usable true m s then (true,s)
  else if atEnd false m s then (false,s)
  else if atEnd true m (pad s) then (true,pad s)
  else if atEnd false m (pad s) then (false,pad s)
  else (true,s).
Definition formulaText m s :=
  let '(d,payload):=choose m s in candidate d m payload.
"""


def extract_writer():
    if __package__:
        from .viewport import editor_declaration
    else:
        from viewport import editor_declaration
    body=editor_declaration("../document/markdownwriter.cpp","Markdown::formulaText",
                            "FunctionDecl","formulaText",definition=True)
    return writer(body["inner"][-1]["inner"])
