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
    (source,display,separate,payload,fence,protect,dollars,guard,alternate,second,
     padded,third,spaced,fourth,default)=body
    expect(init(source,"source"),("format.stringProperty","Source"))
    expect(init(display,"display"),("format.boolProperty","Display"))
    expect(init(separate,"separate"),("&&",("&&",("&&",("&&","display",("!",("linked","format"))),("!","inCell")),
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
    safe=("operator+",("operator+","fence",("protect","source")),"fence")
    checked(early(protect,safe)==("needsProtection","source",("||","inCell",
            ((("construct","QTextCursor","block"),"currentTable"),)),("linked","format")),"protect before embedding")
    returned(default,safe)
    # From a known opener, an absolute match at width + length is
    # equivalent to a relative match at length. The scan includes the
    # proposed closer, since a payload may quote or overlap it.
    return """From Corelib Require Import Lists.ListDef.
Require Import EditRender MathProgram MathScope SourceLex PayloadProgram.
Definition pad (s:Text) := 32::s++[32].
Definition candidate d m s := beginToken d m++s++endToken d m.
Definition atEnd d m s :=
  match closeAt d m (s++endToken d m) with
  | None=>false | Some n=>Nat.eqb n (length s) end.
Definition usable d m s :=
  andb (orb (negb d) (orb m (negb (Nat.eqb (peek s) 36)))) (atEnd d m s).
Definition nativeChoice m s :=
  if usable true m s then Some (true,s)
  else if atEnd false m s then Some (false,s)
  else if atEnd true m (pad s) then Some (true,pad s)
  else if atEnd false m (pad s) then Some (false,pad s)
  else None.
Definition paddedLine (s:Text) := 10::s++[10].
Definition choice m (separate force:bool) source :=
 let payload:=if separate then paddedLine source else source in
 if needsProtection source force then (true,protectedTex source)
 else match nativeChoice m payload with
      | Some answer=>answer | None=>(true,protectedTex source) end.
Definition spell m separate force source :=
  let '(d,payload):=choice m separate force source in candidate d m payload.
Definition authored m separate cell label s := spell m separate (collisions cell label s) s.
Definition formulaText m s := authored m false false false s.
"""


def extract_writer():
    if __package__:
        from .viewport import editor_declaration
    else:
        from viewport import editor_declaration
    body=editor_declaration("../document/markdownwriter.cpp","Markdown::formulaText",
                            "FunctionDecl","formulaText",definition=True)
    return writer(body["inner"][-1]["inner"])


def payload_program(m,marker):
    returned(m['protect'][0],('operator+',('operator+',('prefix.toString',),
                               ('attribute','source',False,False)),'58'))
    guard,ordinary=m['read']
    checked(early(guard,('decodeEntities',((('value.sliced',('prefix.size',)),'chopped'),'1')))==
            ('&&',('&&',('>',('value.size',),('prefix.size',)),('value.startsWith','prefix','default')),
             ('value.endsWith','58')),'one layer of payload quoting')
    returned(ordinary,('value.toString',))
    gate,loop,done=m["needsProtection"]
    checked(early(gate,True)==('||',('||',('source.isEmpty',),('operator!=',('source.trimmed',),'source')),
                 ('source.startsWith','prefix','default')),"ordinary payload")
    start,_,end,inc,body=loop["inner"]
    expect(init(start,"i"),"0")
    expect(end,("<","i",("source.size",)))
    expect(inc,("++","i"))
    unit,next_,risk=body["inner"]
    def char(i): return ((("operator[]","source",i),"unicode"),)
    expect(init(unit,"c"),char("i"))
    step=("+","i","1")
    expect(init(next_,"next"),("if",("<",step,("source.size",)),char(step),"0"))
    checked(early(risk,True)==("conflict","c","next",("alpha","next"),"cell","label"),"contextual guard")
    returned(done,False)
    import json
    prefix='::'.join(str(c) for c in json.loads(marker.removeprefix('u')).encode('ascii'))
    return '''From Corelib Require Import Lists.ListDef.
Require Import EditRender SourceLex LinkWireProgram.
Require FormulaGuard HtmlKernel.
Definition prefix:Text := %s::[].
Fixpoint collisions (cell label:bool) (s:Text) :=
 match s with
 | []=>false
 | c::rest=>let next:=match rest with []=>0 | v::_=>v end in
   orb (FormulaGuard.conflict c next (HtmlKernel.alpha next) cell label) (collisions cell label rest)
 end.
Definition protectedTex s := prefix++attribute false false s++[58].
Definition needsProtection s force :=
 orb (orb (orb (isEmpty s) (negb (same (trim s) s))) (starts prefix s)) force.
''' % prefix


def extract_payload():
    if __package__:
        from .viewport import editor_declaration, walk
    else:
        from viewport import editor_declaration, walk
    m=methods("document/formulasource.h","Formula::Payload",{"protect":1,"read":1,"needsProtection":3})
    declaration=editor_declaration("../document/formulasource.h","Formula::Payload::prefix","VarDecl","prefix")
    marker,=[x['value'] for x in walk(declaration) if x.get('kind')=='StringLiteral']
    return payload_program(m,marker)


def continuation_program(s):
    start,result,cover,base,copy,case,all_,body,fast,_,_,pending,trim,parse,ranges,more,done=s
    checked(early(start,("fields","line","fieldDefault"))==("&&",("==","incoming","None"),
            ("!",("mayHaveFormula","line"))),"a display continuation cannot take the ordinary fast path")
    expect(init(result,"result"),("fields","line","fieldDefault"))
    op,paint=init(cover,"cover")["inner"][-1]["inner"][0]["inner"]
    expect(op,(">","end","start"))
    expect(paint,("fill_n",("+",("result.text.data",),"start"),("-","end","start"),("construct","QChar","120")))
    expect(init(base,"first"),"0")
    expect(init(copy,"projection"),("defaultValue","QString"))
    expect(case["inner"][0],("!=","incoming","None"))
    blank,mask,syntax,find,miss,stop,hide=case["inner"][1]["inner"]
    checked(early(blank,("fields","line","fieldDefault"))==((("line.trimmed",),"isEmpty"),),"empty row barrier")
    expect(mask,("operator=","projection",("shield","line")))
    expect(init(syntax,"syntax"),("mathSyntax","projection"))
    expect(init(find,"end"),("close","syntax","0",("==","incoming","Dollars"),True))
    expect(miss["inner"][0],("<","end","0"))
    whole,carry,ret=miss["inner"][1]["inner"]
    expect(whole,("operator()","cover","0",("line.size",)))
    expect(carry,("=","result.next","incoming"))
    returned(ret,"result")
    expect(stop,("=","first",("+","end","2")))
    expect(hide,("operator()","cover","0","first"))
    checked(early(all_,"result")==("==","first",("line.size",)),"nothing follows the closer")
    expect(init(body,"body"),("if","first",("line.mid","first","default"),"line"))
    checked(early(fast,"result")==("!",("mayHaveFormula","body")),"no new opener")
    expect(init(pending,"open"),("-","1"))
    expect(trim["inner"][0],"first")
    expect(trim["inner"][1],("operator=","projection",("projection.mid","first","default")))
    expect(parse,("maskMarkdown","body","ranges","ignored","nullptr",("&","open"),
           ("if","first",("&","projection"),"nullptr")))
    expect(ranges["inner"][-1],("operator()","cover",("+","first","item.start"),("+","first","item.end")))
    expect(more["inner"][0],(">=","open","0"))
    fill,kind=more["inner"][1]["inner"]
    expect(fill,("operator()","cover",("+","first","open"),("line.size",)))
    expect(kind,("=","result.next",("if",("operator==",("body.at","open"),"36"),"Dollars","Brackets")))
    returned(done,"result")
    return """From Corelib Require Import Lists.ListDef.
Require Import EditRender SourceLex MathProgram.
Inductive Result := Barrier | Carry | Resume (first:nat) (body projection:Text).
Definition resume dollars line projection syntax :=
 if blank line then Barrier else
 match closeAt dollars true syntax with
 | None=>Carry
 | Some n=>let first:=n+2 in Resume first (skipn first line) (skipn first projection)
 end.
Definition issue first (item:Span):=(first+MathProgram.first item,first+stop item).
"""


def extract_continuation():
    if __package__:
        from .viewport import editor_declaration
    else:
        from viewport import editor_declaration
    f=editor_declaration("../document/formulasource.h","Formula::syntax","FunctionDecl","syntax",definition=True)
    return continuation_program(f['inner'][-1]['inner'])
