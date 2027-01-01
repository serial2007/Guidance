"""Consumption order and the half-open writes on a detached clipboard
document. Each QTextBlock and original HTML tag is a separate observation.
The external importer is not assumed to decode TeX."""
if __package__:
    from .frames import methods,init,expect,early,returned,checked,expr,strip
    from .viewport import unique,walk
else:
    from frames import methods,init,expect,early,returned,checked,expr,strip
    from viewport import unique,walk


def extract_web_formula():
    m=methods('editor/webformula.h','Markdown::WebFormula',
              dict(prepare=1,hasSources=0,restore=3,collect=1,finish=3,plan=2,scan=5,barrier=1,fixed=1))
    m.update(methods('editor/writingpage.h','WritingPage',
              dict(insertClipboard=4,readClipboardHtml=3,pasteText=4,sourceClipboardMarkdown=2,insertBodyFragment=2,preparePastedImages=4)))
    return lower(m)


def route(m):
    s=m["insertClipboard"]
    checked(early(s[9],("operator()","pasteFallback"))==("==","mode","Plain"),"literal before HTML")
    expect(init(s[19],"preferMarkdown"),("prefer",("!=","mode","Plain"),("!",("markdown.isEmpty",)),
        "htmlImage","imageOnly","webGrid",("&&",("&&","webGrid",("!",("markdown.isEmpty",))),
        ("!",((("tableRows","markdown"),"isEmpty"),)))))
    expect(s[21]["inner"][0],"preferMarkdown")
    expect(s[21]["inner"][1]["inner"][0],("operator()","pasteMarkdownFlavor","markdown","default"))
    returned(s[21]["inner"][1]["inner"][1],None)
    branch=s[29]["inner"][1]["inner"]
    expect(init(branch[4],"asMarkdown"),("&&",("||","markdownDefault",("==","mode","Markdown")),("!","imageOnly")))
    expect(init(s[14],"html"),("math.prepare",("webImages",("officeLists",("mime.html",)))))
    returned(m["hasSources"][0],("!",("this.embedded.isEmpty",)))
    guard,stripStyle,keep=branch[5]["inner"]
    expect(guard,"asMarkdown")
    for node,arg in [(stripStyle,("project","html","Strip","default")),(keep,("this.normalizeClipboardHtml","html"))]:
        checked(early(unique(node["inner"]),("operator()","pasteFallback"))==
                ("!",("this.readClipboardHtml","fragment",arg,"plain")),"detached rejection uses text only")
    checked(early(m["readClipboardHtml"][0],True)==("read","fragment","html"),"one import decision")
    returned(m["readClipboardHtml"][-1],False)
    checked(early(branch[6],None)==("!",("acceptTableFragment","this","target","fragment")),"table admission")
    expect(branch[7],("normalizeWebBody","fragment","plain"))
    expect(branch[9],("math.restore","fragment",("this.document",),"asMarkdown"))
    expect(init(branch[10],"preview"),("if",("pixels","webGrid","imageOnly"),"image",("rect",)))
    md,code=branch[11]["inner"]
    expect(md,"asMarkdown")
    for prepare in (code["inner"][0],branch[14]):
        checked(early(prepare,None)==("!",("this.preparePastedImages","grant","fragment","preview","default")),
                "assets after math")
    expect(code["inner"][2],("operator()","pasteMarkdownFlavor",("write",("&","fragment"),True,"default"),True))
    returned(code["inner"][3],None)
    source=m["sourceClipboardMarkdown"][3]["inner"][1]["inner"]
    checked(early(source[2],("defaultValue","QString"))==
            ("!",("this.readClipboardHtml","grid","html",("mime.text",))),"no partial source")
    installed=source[3]["inner"][1]["inner"]
    expect(installed[3],("math.restore","grid",("this.document",),True))
    returned(installed[-1],("write",("&","grid"),True,"default"))
    pure=m["pasteText"][11]["inner"][1]["inner"]
    fn,doc,source,factory,reflow,mode=strip(pure[1])["inner"]
    checked(list(map(expr,(fn,doc,source,mode)))==["readMarkdown",("&","stripped"),"pasted","Metadata"],
            "recognize before stripping")
    expect(pure[3],("operator=","markdownText",("write",("&","stripped"),True,"default")))


def lower(m):
    route(m)
    guard,inherit,display,consume,emit=m["finish"]
    checked(early(guard,None)==("!",("replace",("!","e.literal"),("!",("e.value.source.isEmpty",)),
            ("-",("parts.size",),"e.base"),"e.renderer")),"unique complete owner")
    expect(inherit["inner"][1],("operator=","e.value.source",((("parts.last",),"value"),"source")))
    expect(display["inner"][1],("|=","e.value.display",((("parts.last",),"value"),"display")))
    expect(consume,("parts.resize","e.base"))
    expect(emit,("parts.append",("fields","e.first","past",("move","e.value"))))
    names=[x["value"] for x in walk(m["barrier"][0]) if x.get("kind")=="StringLiteral"]
    checked(names==['u"'+x+'"' for x in ("table","tr","td","th","thead","tbody","tfoot")],"structural barriers")
    collect=m["collect"][2]["inner"][-1]["inner"]
    expect(init(collect[9],"stop"),("attributes","s","i"))
    expect(collect[15]["inner"][0],("barrier","key"))
    expect(collect[15]["inner"][1]["inner"][0],("stack.clear",))
    checked(collect[15]["inner"][1]["inner"][1]["kind"]=="ContinueStmt","no borrowing across cells")
    close=collect[16]["inner"][1]["inner"]
    expect(close[1]["inner"][0],("operator!=", (("stack.last",),"name"),"key"))
    expect(close[1]["inner"][1]["inner"][0],("stack.clear",))
    expect(init(close[2],"e"),("stack.takeLast",))
    expect(close[3]["inner"][0],("&&",("&&","e.annotation",("!","e.literal")),("!",("stack.isEmpty",))))
    source,raw=close[3]["inner"][1]["inner"]
    expect(init(source,"source"),("s.sliced","e.body",("-","first","e.body")))
    expect(raw["inner"][0],("!",("source.contains","60","default")))
    scan=raw["inner"][1]["inner"][0]["inner"]
    expect(init(scan[0],"it"),("stack.rbegin",))
    expect(scan[2],("operator!=","it",("stack.rend",)))
    expect(scan[3],("operator++","it"))
    checked(scan[-1]["inner"][-1]["kind"]=="BreakStmt","closest owner")
    expect(init(collect[17],"e"),("fields","key","first","stop",("parts.size",),"fieldDefault",
           "fieldDefault","fieldDefault",("fields",("defaultValue","QString"),"fieldDefault")))
    expect(collect[21]["inner"][1]["inner"][0]["inner"][-1],("fields","tag","fields"))
    values={x["value"] for x in walk(collect[21]) if x.get("kind")=="StringLiteral"}
    checked({'u"application/x-tex"','u"application/x-latex"','u"data-tex"','u"data-latex"',
             'u"annotation"','"katex"','u"math/tex"','u"math/tex;mode=display"'}<=values,("explicit sources",values))
    expect(close[4],("finish",("move","e"),"stop","parts"))
    web=m["prepare"]
    expect(init(web[2],"parts"),("collect","html"))
    gate,name,record,prior,insert,step=web[7]["inner"][-1]["inner"]
    expect(gate["inner"][0],("!",("inside","copied","piece.first","piece.past",("html.size",))))
    expect(record,("this.embedded.insert","name","piece.value"))
    expect(prior,("operator+=","result",((("construct","QStringView","html"),"sliced"),"copied",("-","piece.first","copied"))))
    expect(step,("=","copied","piece.past"))
    returned(web[8],("operator+","result",("html.mid","copied","default")))
    s=m["scan"]
    checked(early(s[0],None)==(">=","first","stop"),"positive lane")
    expect(init(s[1],"text"),((("row.sliced",("-","first",("b.position",)),("-","stop","first")),"toString"),))
    expect(s[4],("source.replace","LineSeparator","10","default"))
    checked(early(s[7],None)==("!",("maskMarkdown","source","items","masked","default","default","default")),
            "shared formula reader")
    expect(init(s[8],"previous"),"0")
    check,_,point,save,step=s[9]["inner"][-1]["inner"]
    checked(early(check,None)==("!",("inside","previous","item.start","item.end",("source.size",))),"raw coordinates")
    expect(point,("at.setPosition",("+",("+","first","item.start"),"1"),"default"))
    expect(save,("changes.append",("fields",("+","first","item.start"),("+","first","item.end"),
                                  ("at.charFormat",),("fields","item.source","item.display"))))
    expect(step,("=","previous","item.end"))
    p=m["plan"]
    expect(init(p[0],"code"),("||",("verbatim","b"),((("b.blockFormat",),"nonBreakableLines"),)))
    expect(init(p[3],"start"),("b.position",))
    loop=p[5]["inner"][-1]["inner"]
    expect(init(loop[2],"at"),("frag.position",))
    expect(init(loop[3],"image"),("face.isImageFormat",))
    expect(init(loop[4],"opaque"),("||",("face.hasProperty","Reading"),("face.boolProperty","Escaped")))
    expect(init(loop[5],"mono"),("fixed","face"))
    expect(init(loop[6],"sameLink"),("&&",("operator==","link",("face.anchorHref",)),
           ("||",("link.isEmpty",),("operator==","title",("face.toolTip",)))))
    expect(loop[9],("operator=","title",("face.toolTip",)))
    boundary,flush=loop[7]["inner"]
    expect(boundary,("!",("lane","code","mono","image","opaque","sameLink")))
    expect(flush["inner"][0],("scan","b","row","start","at","changes"))
    expect(flush["inner"][1],("=","start","at"))
    expect(loop[8],("operator=","link",("face.anchorHref",)))
    get,hit=loop[10]["inner"][1]["inner"]
    expect(init(get,"value"),("this.embedded.constFind",((("face.toImageFormat",),"name"),)))
    expect(hit["inner"][0],("operator!=","value",("this.embedded.cend",)))
    expect(hit["inner"][1]["inner"][-1],("changes.append",("fields",("+","at","i"),("+",("+","at","i"),"1"),
                                         "face",("operator*","value"))))
    expect(loop[11]["inner"][0],("||",("||",("||","code","mono"),"image"),"opaque"))
    expect(loop[11]["inner"][1],("=","start",("+","at",("frag.length",))))
    expect(p[6],("scan","b","row","start",("-",("+",("b.position",),("b.length",)),"1"),"changes"))
    r=m["restore"]
    expect(r[1]["inner"][-1],("this.plan","b","changes"))
    expect(r[6]["inner"][-1],("authored.append","change.value.source"))
    expect(init(r[7],"expanded"),("expand","authored"))
    expect(r[9],("edit.beginEditBlock",))
    expect(init(r[10],"next"),("-",("fragment.characterCount",),"1"))
    init_,_,gate,_,body=r[11]["inner"]
    expect(init(init_,"i"),("construct","int",("changes.size",)))
    expect(gate,(">",("--","i"),"0"))
    b=body["inner"]
    expect(init(b[0],"change"),("changes.at","i"))
    expect(b[1]["inner"][0],("!",("inside","0","change.start","change.end","next")))
    checked(b[1]["inner"][1]["kind"]=="ContinueStmt","release guard")
    expect(init(b[5],"mode"),("if","serializing","Metadata","Render"))
    expect(b[7]["inner"][1],("operator=","format",("makeFormat","tex","v.display","fallback","zoom","target","Metadata")))
    expect(b[8],("retainSource","format","v.source","tex"))
    expect(b[10],("format.merge",("inlineDecorations","change.inherited","v.display")))
    expect(b[11],("edit.setPosition","change.start","default"))
    expect(b[12],("edit.setPosition","change.end","KeepAnchor"))
    expect(b[13]["inner"][2],("edit.insertText",("construct","QString","ObjectReplacementCharacter"),"format"))
    expect(b[14],("=","next","change.start"))
    expect(r[12],("edit.endEditBlock",))
    return program


program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender Clipboard PasteFormulaKernel FormulaReceiptsProgram FormulaWriterProgram.
Inductive Path := Literal | Supplied | ImportGrid | Other.
Definition route plain md defaultMD provided img grid mdGrid emptyView plainEmpty other formula looks carrier code :=
 let only:=andb (andb (andb emptyView (negb grid)) (negb carrier)) (negb code) in
 if plain:bool then Literal else if prefer true provided img only grid (andb grid (andb provided mdGrid)) then Supplied
 else match webChoice md (negb md) defaultMD plainEmpty false emptyView grid other img formula looks carrier code
      with WebFragment=>ImportGrid | _=>Other end.
Record Value:=value {body:Text; display:bool}.
Record Change:=change {lo:nat;hi:nat;tex:Value}.
Definition materialize base pos r:=
 change (base+pos) (base+(pos+width r)) (value (payload r) (displayed r)).
Definition render v:=authored (display v) false true false (body v).
Inductive Atom:=Glyph (unit:nat) | Picture (key:nat) | Object (data:Value) | Cell (id:nat).
Definition put (s:list Atom) x:=
 firstn (lo x) s++Object (tex x)::skipn (hi x) s.
Fixpoint install (s:list Atom) (next:nat) (xs:list Change) :=
 match xs with []=>(next,s)
 | x::tail=>let '(limit,t):=install s next tail in
    if inside 0 (lo x) (hi x) limit then (lo x,put t x) else (limit,t) end.
Fixpoint admit previous limit xs :=
 match xs with []=>[]
 | x::tail=>if inside previous (lo x) (hi x) limit
            then x::admit (hi x) limit tail else [] end.
Definition convert code fixed image literal sameLink :=
 lane code fixed image literal sameLink.
Definition owner (scoped known renderer:bool) n:=replace scoped known n renderer.
Record Carrier:=carrier {opening:nat;closing:nat;data:Value}.
Definition closeFrame first past scoped renderer s block (prior inside_:list Carrier) :=
 let local:=negb (Nat.eqb (length s) 0) in
 if owner scoped local renderer (length inside_) then
 let v:=match inside_ with
 | []=>value s block
 | h::_=>value (if local then s else body (data h)) (orb block (display (data h))) end in
 prior++[carrier first past v]
 else prior++inside_.
Fixpoint assemble (raw:Text) (tag:nat->Text) (index from:nat) (xs:list Carrier) :=
 match xs with
 | []=>(skipn from raw,[])
 | x::tail=>
   if inside from (opening x) (closing x) (length raw)
   then let '(suffix,entries):=assemble raw tag (S index) (closing x) tail in
        (selected raw from (opening x-from)++tag index++suffix,(index,data x)::entries)
   else assemble raw tag index from tail end.
"""
