"""Lower highlights and preedit to logical intervals. Native row boxes,
font metrics, transforms and the IME's own temporary ink are observations.
"""
if __package__:
    from .frames import methods,expect,init,early,returned,checked,expr,strip
    from .viewport import editor_declaration,unique,walk
else:
    from frames import methods,expect,init,early,returned,checked,expr,strip
    from viewport import editor_declaration,unique,walk


def extract_highlight():
    m=methods("editor/editor.h","Rendering::HighlightBands",dict(collect=5,extend=11,boundaries=3))
    m.update(methods("editor/editor.h","Rendering::HighlightBands::Height",dict(include=2)))
    m["prepare"]=editor_declaration("editor.h","TextDecoration::prepare","FunctionDecl",
                                    "prepare",definition=True)["inner"][-1]["inner"]
    template=editor_declaration("monometrics.h","MonoMetrics::outsidePreedit",
                                "FunctionTemplateDecl","outsidePreedit")
    return lower(m,template)


def lower(m,template):
    empty,unchanged,cut,tail=template["inner"][1]["inner"][-1]["inner"]
    checked(early(empty,None)==("<=","length","0"),"positive span")
    expect(unchanged["inner"][0],("||",("||",("<","at","0"),("<=","count","0")),
           ("<=",("+","first","length"),"at")))
    accept,finish=unchanged["inner"][1]["inner"]
    expect(accept,("append","first","length"))
    checked(finish["kind"]=="ReturnStmt","single emission")
    expect(cut["inner"][0],("<","first","at"))
    before,shorten,reset=cut["inner"][1]["inner"]
    expect(before,("append","first",("-","at","first")))
    expect(shorten,("-=","length",("-","at","first")))
    expect(reset,("=","first","at"))
    expect(tail,("append",("+","first","count"),"length"))
    prep=m["prepare"]
    _,_,guard,_,rules,_,_,emit=prep[5]["inner"][-1]["inner"]
    checked(rules["kind"]=="CompoundStmt","composition must not disable the block's decorations")
    expect(guard["inner"][0],("&&",("f.isImageFormat",),("||",("!",("isFormula","f")),
                                      ("f.boolProperty","Display"))))
    u,s,o,record=rules["inner"]
    expect(u["inner"][0],("==",("f.underlineStyle",),"SingleUnderline"))
    expect(u["inner"][1]["inner"][0],("display.setFontUnderline",False))
    for node,key in [(s,"StrikeOut"),(o,"Overline")]:
        expect(node["inner"][0],("&&",("!",("f.isImageFormat",)),("f.font"+key,)))
        expect(node["inner"][1],("display.setFont"+key,False))
    expect(record["inner"][0],("!",("display.isEmpty",)))
    _,font,em,use=record["inner"][1]["inner"]
    expect(init(font,"font"),((("f.font",),"resolve"),((("block.document",),"defaultFont"),)))
    expect(init(em,"em"),((("construct","QFontInfo","font"),"pixelSize"),))
    expect(use["inner"][1],("display.setProperty","Em",("construct","qreal","em")))
    checked([expr(x) for x in emit["inner"][:-1]]==["outsidePreedit",("-",("part.position",),
          ("block.position",)),("part.length",),("layout.preeditAreaPosition",),"composing"],"IME extent")
    expect(emit["inner"][-1]["inner"][-1]["inner"][0],("ranges.append",("fields","start","length","display")))
    _,size,replace=m["include"]
    expect(init(size,"size"),("-",("qCeil",("native.bottom",)),("qFloor",("native.top",))))
    expect(replace["inner"][0],(">","size","this.pixels"))
    expect(replace["inner"][1]["inner"][0],("=","this.pixels","size"))
    source=m["collect"]
    group=source[7]["inner"][-1]["inner"][-1]
    expect(group["inner"][0],"object")
    expect(group["inner"][1]["inner"][0],("outsidePreedit","a","n","ime","extra","exclude"))
    begin,end,first,last,skip,_,loop,empty,allocate,want,store=source[11]["inner"][-1]["inner"]
    draw=unique(source[-1]["inner"][-1]["inner"])
    expect(store,("wrapped.append",("fields","from","to",("first.lineNumber",),("last.lineNumber",),"s.brush","height")))
    expect(init(source[-3],"edges"),("boundaries","layout","box","wanted"))
    expect(init(begin,"from"),("+","s.from",("if",("&&",(">=","ime","0"),(">=","s.from","ime")),"extra","0")))
    expect(init(end,"to"),("+","s.to",("if",("&&",(">=","ime","0"),(">","s.to","ime")),"extra","0")))
    expect(init(first,"first"),("layout.lineForTextPosition","from"))
    expect(init(last,"last"),("layout.lineForTextPosition",("-","to","1")))
    checked(skip["inner"][1]["kind"]=="ContinueStmt","already native")
    for scan in (loop,want):
        start,_,test,inc,body=scan["inner"]
        expect(init(start,"i"),("first.lineNumber",))
        expect(test,("<=","i",("last.lineNumber",)))
        expect(inc,("++","i"))
    active,include=loop["inner"][-1]["inner"]
    expect(active,("!",("intrinsic.contains","i")))
    expect(include,("height.include",("layout.lineAt","i"),("box.top",)))
    expect(init(draw["inner"][0],"i"),"s.first")
    expect(draw["inner"][2],("<=","i","s.last"))
    expect(draw["inner"][3],("++","i"))
    _,a,z,gate,split=draw["inner"][-1]["inner"]
    expect(init(a,"a"),("qMax","s.from",("line.textStart",)))
    expect(init(z,"z"),("qMin","s.to",("+",("line.textStart",),("line.textLength",))))
    expect(gate["inner"][0],("!",("ordinary",("intrinsic.contains","i"),("<","a","z"))))
    expect(split["inner"][0],("||",("||",("||",("<","ime","0"),("!","extra")),("<=","z","ime")),
                                      (">=","a",("+","ime","extra"))))
    def add(a,b,skip):
        return ("extend","out","clip","box","edges","line",a,b,"s.brush","s.height","source",skip)
    expect(unique(split["inner"][1]["inner"]),add("a","z",("if",("&&",(">=","ime","0"),(">=","a",("+","ime","extra"))),"extra","0")))
    left,right=split["inner"][2]["inner"]
    expect(left["inner"][0],("<","a","ime"))
    expect(left["inner"][1],add("a","ime","0"))
    expect(right["inner"][0],("<",("+","ime","extra"),"z"))
    expect(right["inner"][1],add(("+","ime","extra"),"z","extra"))
    paint=m["extend"]
    expect(init(paint[5],"need"),("construct","int",("difference","height.pixels",("-","past","first"))))
    expect(init(paint[7],"headroom"),("qMax","0",("-","first","upper")))
    expect(init(paint[8],"footroom"),("qMax","0",("-","lower","past")))
    expect(init(paint[10],"up"),("construct","int",("above","headroom","footroom","need","prefer")))
    expect(init(paint[11],"down"),("construct","int",("below","footroom","need","up")))
    checked([expr(n["inner"][-1]) for n in paint[12]["inner"]]==[("-","first","up"),("+","past","down")],
            "restrict to missing strips")
    return program


program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender HighlightKernel.
Fixpoint tallest (rs:list (bool*nat)) n:=match rs with
 | []=>n | (intrinsic,h)::t=>tallest t (if intrinsic then n else if Nat.ltb n h then h else n) end.
Definition supplement native target a b pref :=
 let need:=difference target native in
 let up:=above a b need pref in (up,below b need up).
Definition Paired:=(nat*nat)%type.
Definition outside first n (pre:option (nat*nat)) :list Paired:=
 if Nat.eqb n 0 then [] else
 match pre with
 | None=>[(first,n)]
 | Some (at_,len)=>
   if orb (Nat.eqb len 0) (Nat.leb (first+n) at_) then [(first,n)]
   else if Nat.ltb first at_ then (first,at_-first)::[(at_+len,n-(at_-first))]
   else [(first+len,n)] end.
Definition strips a z intrinsic (pre:option (nat*nat)):list Paired:=
 if ordinary intrinsic (Nat.ltb a z) then
 match pre with
 | None=>[(a,z)] | Some (pos,k)=>
 if orb (orb (Nat.eqb k 0) (Nat.leb z pos)) (Nat.leb (pos+k) a) then [(a,z)] else
 (if Nat.ltb a pos then [(a,pos)] else []) ++ (if Nat.ltb (pos+k) z then [(pos+k,z)] else [])
 end else [].
"""


def origin(m):
    returned(unique(m["of"]),("fields",("layout.preeditAreaPosition",),
                ("construct","int",((("layout.preeditAreaText",),"size"),))))
    old,active=m["logical"]
    checked(early(old,"position")==("||",("<","this.at","0"),("<","position","this.at")),"unshifted prefix")
    returned(active,("if",("<",("-","position","this.at"),"this.count"),("-","1"),("-","position","this.count")))
    returned(unique(m["visible"]),("if",("&&",(">=","this.at","0"),("||",(">","position","this.at"),
               ("&&","after",("==","position","this.at")))),("+","position","this.count"),"position"))
    image,fallback=m["resizeInlineObject"]
    expect(image["inner"][0],("format.isImageFormat",))
    column,valid=image["inner"][1]["inner"]
    expect(init(column,"column"),("item.textPosition",))
    expect(valid["inner"][0],("&&",(">=","column","0"),("<=","column","pos")))
    start,block,bound=valid["inner"][1]["inner"]
    expect(init(start,"start"),("-","pos","column"))
    expect(init(block,"block"),((("this.document",),"findBlock"),"start"))
    expect(bound["inner"][0],("&&",("block.isValid",),("==",("block.position",),"start")))
    at,inside=bound["inner"][1]["inner"]
    expect(init(at,"at"),((("of",("block.layout",)),"logical"),"column"))
    expect(inside["inner"][0],("&&",(">=","at","0"),("<","at",("-",("block.length",),"1"))))
    display,accept=inside["inner"][1]["inner"]
    expect(init(display,"display"),("this.displayFormat",("+","start","at")))
    expect(accept["inner"][0],("display.isImageFormat",))
    assign,done=accept["inner"][1]["inner"]
    expect(assign,("this.resizeInlineObject","item",("+","start","at"),"display"))
    checked(done["kind"]=="ReturnStmt","one projected size")
    expect(fallback,("this.resizeInlineObject","item","pos","format"))
    return offsets


def extract_preedit_position():
    m=methods("editor/editor.h","Rendering::ViewportLayout",dict(resizeInlineObject=3))
    m.update(methods("editor/monometrics.h","MonoMetrics::Preedit",dict(logical=1,visible=2,of=1)))
    return origin(m)


offsets="""From Corelib Require Import Lists.ListDef.
Require Import EditRender.
Definition logical (pre:option (nat*nat)) p :=
 match pre with None=>Some p| Some (a,n)=>
  if Nat.ltb p a then Some p else if Nat.ltb (p-a) n then None else Some (p-n) end.
Definition visible (pre:option (nat*nat)) p after :=
 match pre with None=>p | Some (a,n)=>
  if orb (Nat.ltb a p) (andb after (Nat.eqb p a)) then p+n else p end.
Record Block:=block { start:nat; size:nat; composition:option (nat*nat) }.
Definition original (lookup:nat->option Block) pos column :=
 if Nat.leb column pos then let b:=pos-column in
   match lookup b with
   | None=>None | Some obs=>if Nat.eqb (start obs) b then
     match logical (composition obs) column with
     | None=>None | Some i=>if Nat.ltb i (size obs) then Some (b+i) else None end
     else None end
 else None.
"""


def extract_grid_repair():
    m=methods("editor/editor.h","MarkdownSourceEdit",dict(refreshCompositionFormats=1))
    m["panel"]=methods("editor/editor.h","FormulaSourceEdit",dict(refreshCompositionFormats=1))["refreshCompositionFormats"]
    m["gridReady"]=editor_declaration("monometrics.h","MonoMetrics::gridReady","FunctionDecl","gridReady",definition=True)["inner"][-1]["inner"]
    m["missingGrid"]=editor_declaration("monometrics.h","MonoMetrics::missingGrid","FunctionTemplateDecl","missingGrid")["inner"][1]["inner"][-1]["inner"]
    m["isolate"]=editor_declaration("monometrics.h","MonoMetrics::isolateGridPreedit",
                                  "FunctionDecl","isolateGridPreedit",definition=True)["inner"][-1]["inner"]
    return repair(m)


def repair(m):
    block,layout,pre,zero,loop,result=m["gridReady"]
    checked(early(block,True)==("||",("!",("block.isValid",)),("<=",("block.length",),"1")),"no text")
    expect(init(layout,"layout"),("block.layout",))
    expect(init(pre,"pre"),("of","layout"))
    expect(init(zero,"end"),"0")
    expect(loop["inner"][1]["inner"][0]["inner"][-1],("layout.formats",))
    skip,gap,reject,advance=loop["inner"][-1]["inner"]
    expect(skip["inner"][0],("||",("span.format.boolProperty","PreeditGrid"),
           ("!",("span.format.hasProperty","FontStyleStrategy"))))
    checked(skip["inner"][1]["kind"]=="ContinueStmt","exclude transient and unresolved formats")
    expect(gap["inner"][0],("&&",(">=","pre.at","0"),(">=","end","pre.at")))
    expect(gap["inner"][1],("=","end",("qMax","end",("+","pre.at","pre.count"))))
    checked(early(reject,False)==(">","span.start","end"),"actual coverage")
    expect(advance,("=","end",("qMax","end",("+","span.start","span.length"))))
    returned(result,(">=","end",("pre.visible",("-",("block.length",),"1"),False)))
    _,scan=m["missingGrid"]
    start,_,limit,step,body=scan["inner"]
    expect(init(start,"b"),("doc.findBlockByNumber","first"))
    expect(limit,("&&",("b.isValid",),("<",("b.blockNumber",),"past")))
    expect(step,("operator=","b",("b.next",)))
    expect(body["inner"][0],("!",("gridReady","b")))
    expect(body["inner"][1],("repair","b"))
    _,rows,restore,prior,check,flush,active=m["refreshCompositionFormats"]
    expect(init(rows,"rows"),("this.surface.visibleBlocks",))
    expect(check,("missingGrid",("this.document",),"rows.first","rows.end","restore"))
    expect(flush["inner"][1],("this.fitVisibleText","default"))
    panel=m["panel"]
    expect(init(panel[-3],"rows"),("this.surface.visibleBlocks",))
    checked([expr(a) for a in panel[-2]["inner"][:-1]]==["missingGrid",("this.document",),"rows.first","rows.end"],
            "same visible check in formula panel")
    for node in [active,panel[-1]]:
        expect(node,("isolateGridPreedit",("this.textCursor",)))
    mask=m["isolate"]
    checked(early(mask[4],None)==("||",("<","gap.at","0"),("<=","gap.count","0")),"active composition")
    expect(init(mask[5],"end"),("+","gap.at","gap.count"))
    past,kept,left,right,changed=mask[10]["inner"][-1]["inner"]
    expect(init(past,"past"),("+","range.start","range.length"))
    expect(kept["inner"][0],("||",("||",("||",("range.format.boolProperty","PreeditGrid"),
          ("<=","past","gap.at")),("<=","end","range.start")),
          ("&&",("<=","gap.at","range.start"),("<=","past","end"))))
    expect(kept["inner"][1]["inner"][0],("next.append","range"))
    checked(kept["inner"][1]["inner"][1]["kind"]=="ContinueStmt","keep native marks intact")
    expect(left["inner"][0],("<","range.start","gap.at"))
    expect(left["inner"][1],("next.append",("fields","range.start",("-","gap.at","range.start"),"range.format")))
    expect(right["inner"][0],("<","end","past"))
    expect(right["inner"][1],("next.append",("fields","end",("-","past","end"),"range.format")))
    expect(changed,("=","changed",True))
    checked(early(mask[11],None)==("!","changed"),"idempotent display refresh")
    expect(mask[12],("layout.setFormats","next"))
    expect(mask[13],((("cursor.document",),"markContentsDirty"),("block.position",),("block.length",)))
    return grid


grid="""From Corelib Require Import Lists.ListDef.
Require Import EditRender PreeditPosition.
Record Range:=span { first:nat; width:nat; composing:bool; resolved:bool }.
Definition skipGap pre n:=match pre with
 | None=>n | Some (a,k)=>if Nat.leb a n then Nat.max n (a+k) else n end.
Fixpoint coverage pre spans end_:option nat:=
 match spans with []=>Some end_ | h::t=>
 if orb (composing h) (negb (resolved h)) then coverage pre t end_ else
 let b:=skipGap pre end_ in
 if Nat.leb (first h) b then coverage pre t (Nat.max b (first h+width h)) else None end.
Definition ready pre spans size:=
 if Nat.eqb size 0 then true else match coverage pre spans 0 with
 | None=>false|Some end_=>Nat.leb (visible pre size false) end_ end.
"""

grid+="""
Definition keep a z s t temp:=
 orb (orb (orb temp (Nat.leb t a)) (Nat.leb z s)) (andb (Nat.leb a s) (Nat.leb t z)).
Definition adjust a z s t temp :list (nat*nat):=
 if keep a z s t temp then [(s,t)] else
  (if Nat.ltb s a then [(s,a)] else [])++(if Nat.ltb z t then [(z,t)] else []).
"""


def extract_leading():
    b=methods("editor/editor.h","Rendering::HighlightBands",dict(boundaries=3))
    return leading(b["boundaries"])


def leading(stmts):
    n,edges,top,bottom,first,past,back,front,result=stmts
    returned(result,"edges")
    expect(init(n,"n"),("construct","int",("wanted.size",)))
    expect(init(edges,"edges"),("+","n","1"))
    def slot(key):
        return ("operator[]","edges",key)
    expect(top,("=",slot("0"),("qRound",("box.top",))))
    expect(bottom,("=",slot("n"),("qRound",("box.bottom",))))
    for lam,rounding,side in ((first,"qFloor","top"),(past,"qCeil","bottom")):
        run=unique(n for n in walk(lam) if n.get("kind")=="LambdaExpr")
        rect=((("layout.lineAt","i"),"naturalTextRect"),)
        returned(unique(run["inner"][-1]["inner"]),(rounding,("+",("box.top",),((rect,side),))))
    b,_,gate,dec,reserve=back["inner"]
    expect(init(b,"i"),("-","n","1"))
    expect(gate,(">","i","0"))
    expect(dec,("--","i"))
    prior=("-","i","1")
    lo,hi=("operator()","past",prior),("operator()","first","i")
    expect(reserve,("=",slot("i"),("qMax",lo,("qMin",hi,("-",("edges.at",("+","i","1")),
                                                             ("wanted.at","i"))))))
    a,_,gate,inc,actions=front["inner"]
    expect(init(a,"i"),"1")
    expect(gate,("<","i","n"))
    expect(inc,("++","i"))
    limits,start,place=actions["inner"]
    checked([expr(x["inner"][-1]) for x in limits["inner"]]==[lo,hi],"same pair of visual lines")
    expect(init(start,"start"),("qMax","low",("+",("edges.at",prior),("wanted.at",prior))))
    expect(place,("=",slot("i"),("qMin",("edges.at","i"),("qMax","start",
                                     ("+","low",("/",("-","high","low"),"2"))))))
    return layout


layout="""From Corelib Require Import Lists.ListDef.
Require Import EditRender.
(* Coordinates are integer offsets from a common origin before the
   first line. Negative reserve results saturate before max(low,...).
   Only non-overlapping neighbouring rectangles have feasible room. *)
Record Pair:=pair { low:nat; high:nat; want:nat }.
Definition reserve p end_:=Nat.max (low p) (Nat.min (high p) (end_-want p)).
Definition place p limit start needed:=
 let first:=Nat.max (low p) (start+needed) in
 Nat.min limit (Nat.max first (low p+Nat.div2 (high p-low p))).
Fixpoint latest pairs end_:=
 match pairs with []=>end_ |h::t=>reserve h (latest t end_) end.
Fixpoint positions pairs before end_ need:=
 match pairs with
 | []=>[end_]
 |h::t=>let e:=place h (latest pairs end_) before need in
         e::positions t e end_ (want h) end.
"""
