"""Consumption order and the half-open writes on a detached clipboard
document. Each QTextBlock and original HTML tag is a separate observation.
The external importer is not assumed to decode TeX."""
if __package__:
    from .frames import methods,init,expect,early,returned,checked,expr,strip
    from .viewport import unique,walk,editor_declaration,lower as logical
else:
    from frames import methods,init,expect,early,returned,checked,expr,strip
    from viewport import unique,walk,editor_declaration,lower as logical


def extract_web_formula():
    m=methods('editor/webformula.h','Markdown::WebFormula',
              dict(prepare=1,hasSources=0,restore=3,collect=1,finish=3,plan=2,scan=5,barrier=1,fixed=1))
    m.update(methods('editor/writingpage.h','WritingPage',
              dict(normalizeWebBody=1,insertClipboard=4,readClipboardHtml=3,pasteText=5,sourceClipboardMarkdown=2,insertBodyFragment=2,preparePastedImages=4)))
    m.update(methods("document/ownercomparison.h","Markdown::OwnerComparison",dict(keepsTables=3,keepsStructure=3)))
    m["blockKind"]=editor_declaration("../document/markdownblocks.h","Markdown::blockKind",
         "FunctionDecl","blockKind",definition=True)["inner"][-1]["inner"]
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
    _,retry,found,clear,_,end=m["readClipboardHtml"]
    expect(retry,("readHtml","fragment","html"))
    expect(found["inner"][0],("!",((("tables",("&","fragment")),"isEmpty"),)))
    returned(found["inner"][1]["inner"][-1],True)
    expect(clear,("fragment.clear",))
    returned(end,False)
    checked(early(branch[6],None)==("!",("acceptTableFragment","this","target","fragment")),"table admission")
    expect(branch[7],("normalizeWebBody","fragment"))
    expect(branch[9],("math.restore","fragment",("this.document",),"asMarkdown"))
    expect(init(branch[10],"preview"),("if",("pixels","webGrid","imageOnly"),"image",("rect",)))
    md,code=branch[11]["inner"]
    expect(md,"asMarkdown")
    for prepare in (code["inner"][0],branch[14]):
        checked(early(prepare,None)==("!",("this.preparePastedImages","grant","fragment","preview","default")),
                "assets after math")
    fallback,commit=code["inner"][2]["inner"]
    expect(fallback,("&&",("!",("this.pasteText","grant",("write",("&","fragment"),True,"default"),
                   True,True,("&","fragment"))),("!",("emptyPaste","fragment"))))
    expect(commit,("this.commitFragment","grant","fragment",False))
    direct=m["pasteText"][7]
    checked(early(direct,True)==("&&",("&&",("!","incoming"),("this.pasteSourceRows.operator bool",)),
            ("operator()","this.pasteSourceRows","grant","pasted","nullptr")),"never bypass incoming owners")
    guard,recover=m["pasteText"][23]["inner"]
    expect(guard,("&&","incoming",("!",("keepsStructure",("*","incoming"),"temp",True))))
    bind,done=recover["inner"]
    expect(bind,("this.commitFragment","grant",("*","incoming"),False))
    returned(done,True)
    expect(m["pasteText"][-2],("this.commitFragment","grant","temp",False))
    returned(code["inner"][3],None)
    source=m["sourceClipboardMarkdown"][3]["inner"][1]["inner"]
    checked(early(source[2],("defaultValue","QString"))==
            ("!",("this.readClipboardHtml","grid","html",("mime.text",))),"no partial source")
    installed=source[3]["inner"][1]["inner"]
    expect(installed[1],("normalizeWebBody","grid"))
    expect(installed[3],("math.restore","grid",("this.document",),True))
    returned(installed[-1],("write",("&","grid"),True,"default"))
    pure=m["pasteText"][11]["inner"][1]["inner"]
    fn,doc,source,factory,reflow,mode=strip(pure[1])["inner"]
    checked(list(map(expr,(fn,doc,source,mode)))==["readMarkdown",("&","stripped"),"pasted","Metadata"],
            "recognize before stripping")
    expect(pure[3],("operator=","markdownText",("write",("&","stripped"),True,"default")))


def normalize(m):
    items,formats=m["normalizeWebBody"]
    start,_,valid,move,body=items["inner"]
    expect(init(start,"b"),("fragment.lastBlock",))
    expect(valid,("b.isValid",))
    expect(move,("operator=","b",("b.previous",)))
    skip,prefix,style,index,indent,marker,cursor,put,insert=body["inner"]
    guard,keep=skip["inner"]
    checked(keep["kind"]=="ContinueStmt","unmarked row retained")
    bypass=logical(expr(guard),{("b.textList",):"listed",((("construct","QTextCursor","b"),"currentTable"),):"table"})
    expect(init(prefix,"prefix"),("listPrefix","b","default","default"))
    expect(init(style,"f"),("b.blockFormat",))
    expect(index,("f.setObjectIndex",("-","1")))
    expect(indent,("f.setIndent","0"))
    expect(marker,("f.clearProperty","BlockMarker"))
    expect(init(cursor,"item"),"b")
    expect(put,("item.setBlockFormat","f"))
    expect(insert,("item.insertText","prefix",("rect",)))
    start,_,valid,move,body=formats["inner"]
    expect(init(start,"b"),("fragment.begin",))
    expect(valid,("b.isValid",))
    expect(move,("operator=","b",("b.next",)))
    f,alignment,height,emit=body["inner"]
    expect(init(f,"f"),("b.blockFormat",))
    expect(alignment["inner"][1],("f.clearProperty","BlockAlignment"))
    expect(height["inner"][1],("setLineSpacing","f",("f.lineHeight",)))
    expect(emit["inner"][1],((("construct","QTextCursor","b"),"setBlockFormat"),"f"))
    return """
(* Only a label at the beginning of a listed table paragraph contributes
   additional characters. The geometry pass has no text operations. *)
Definition webPrefix listed table (marker:Text):Text:=
 if %s then [] else marker.
Definition WebUnit:=(nat*option (bool*Text*Text*Text*bool)*option bool)%%type.
Definition markerColumn (c:nat):WebUnit:=(c,None,Some false).
Record WebRow:=webRow {
 webListed:bool; webTable:bool; webMarker:Text; webMaterial:list WebUnit
}.
Definition webStart r:=webPrefix (webListed r) (webTable r) (webMarker r).
Definition webPresent r:=map markerColumn (webStart r)++webMaterial r.
Fixpoint normalizeWebBody (xs:list WebRow):list (list WebUnit):=
 match xs with []=>[]|r::t=>let rest:=normalizeWebBody t in webPresent r::rest end.
""" % bypass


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
    return program+normalize(m)+table_projection(m)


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


def table_projection(m):
    tables,ends,advance,compare=m["keepsStructure"]
    checked(early(tables,False)==("!",("keepsTables","input","projection","pure")),"table ownership before roles")
    checked([(v["name"],expr(v["inner"][-1])) for v in ends["inner"]]==
            [("before",("input.begin",)),("after",("projection.begin",))],"role iterators")
    skip=unique(init(advance,"advance")["inner"][-1]["inner"])
    checked(skip["kind"]=="WhileStmt","role traversal")
    fmt,*branches,last=m["blockKind"]
    expect(init(fmt,"f"),("block.blockFormat",))
    checks={("code","block"):"(SemanticProgram.code role)",
        ("horizontalRule","block"):"(SemanticProgram.rule role)",
        ("block.textList",):"(match SemanticProgram.listing role with Some _=>true | None=>false end)",
        ("f.headingLevel",):"(negb (Nat.eqb (SemanticProgram.heading role) 0))",
        ("f.intProperty","BlockQuoteLevel"):"(negb (Nat.eqb (SemanticProgram.quote role) 0))",
        ("f.indent",):"(negb (Nat.eqb (SemanticProgram.indentation role) 0))"}
    cond,yes,no=expr(last["inner"][0])[1:]
    isBody=f"(if {checks[cond]} then {str(yes=='Body').lower()} else {str(no=='Body').lower()})"
    for branch in reversed(branches):
        test,ret=branch["inner"]
        checked(ret["kind"]=="ReturnStmt","block classifier return")
        isBody=f"(if {checks[expr(test)]} then {str(expr(ret['inner'][0])=='Body').lower()} else {isBody})"
    skipBody=logical(expr(skip["inner"][0]),{("row.isValid",):"true",
        ("==",("blockKind","row"),"Body"):isBody,("sourceLine","row"):"(SemanticProgram.literal role)",
        ((("row.text",),"contains"),"ObjectReplacementCharacter","default"):
         "(hasObject (SemanticProgram.data x))"})
    expect(skip["inner"][1],("operator=","row",("row.next",)))
    x,y,stop,bad,left,right=compare["inner"][-1]["inner"]
    expect(x,("operator()","advance","before"))
    expect(y,("operator()","advance","after"))
    a,b=(("!",(n+".isValid",)) for n in ("before","after"))
    checked(early(stop,("&&",a,b))==("||",a,b),"matching structural endpoints")
    checked(early(bad,False)==("!",("sameRow","before","after","pure")),"role and contents")
    expect(left,("operator=","before",("before.next",)))
    expect(right,("operator=","after",("after.next",)))
    same,frames,loop,ok=m["keepsTables"]
    checked(early(same,False)==("!",("sameGrids",("&","input"),("&","projected"),"pure")),"whole frame sequence")
    def pair(stmt,expected):
        checked([(v["name"],expr(v["inner"][-1])) for v in stmt["inner"]]==expected,expected)
    pair(frames,[("expected",("tables",("&","input"))),("actual",("tables",("&","projected")))])
    start,_,condition,step,body=loop["inner"]
    expect(init(start,"i"),"0")
    expect(condition,("<","i",("expected.size",)))
    expect(step,("++","i"))
    tables,dimensions,first,blocks,complete=body["inner"]
    pair(tables,[("a",("expected.at","i")),("b",("actual.at","i"))])
    checked(early(dimensions,False)==("||",("!=",("a.rows",),("b.rows",)),
            ("!=",("a.columns",),("b.columns",))),"grid extent")
    block=lambda side,which:(((side+"."+which+"CursorPosition",),"block"),)
    pair(first,[("x",block("a","first")),("y",block("b","first"))])
    expect(blocks["inner"][0],("&&",("x.isValid",),("y.isValid",)))
    equal,left,right,last,advance,other=blocks["inner"][1]["inner"]
    checked(early(equal,False)==("!",("sameRow","x","y","pure")),"typed cell content")
    expect(init(left,"left"),("operator==","x",block("a","last")))
    expect(init(right,"right"),("operator==","y",block("b","last")))
    expect(last["inner"][0],("||","left","right"))
    stop,done=last["inner"][1]["inner"]
    checked(early(stop,False)==("||",("!","left"),("!","right")) and done["kind"]=="BreakStmt","both endpoints")
    expect(advance,("operator=","x",("x.next",)))
    expect(other,("operator=","y",("y.next",)))
    checked(early(complete,False)==("||",("!",("x.isValid",)),("!",("y.isValid",))),"no missing endpoint")
    returned(ok,True)
    return """
Require SemanticProgram StructuralProgram.
Record WebTable:=webTableValue {WebDescriptor:StructuralProgram.Grid; WebHeight:nat; WebWidth:nat;
  WebBody:list SemanticProgram.ObservedRow}.
Fixpoint sameTables (xs ys:list WebTable):bool:=
 match xs,ys with
 | [],[]=>true
 | x::l,y::r=>andb (andb (Nat.eqb (WebHeight x) (WebHeight y)) (Nat.eqb (WebWidth x) (WebWidth y)))
    (andb (SemanticProgram.matchesRows (WebBody x) (WebBody y)) (sameTables l r))
 | _,_=>false end.
Definition keepsTables pure xs ys:=
 andb (StructuralProgram.sameGrids pure (map WebDescriptor xs) (map WebDescriptor ys))
      (sameTables xs ys).
Definition selectedTables pure incoming candidate :=
 if keepsTables pure incoming candidate then candidate else incoming.
Fixpoint hasObject (xs:Text):=match xs with
 | []=>false | c::t=>orb (Nat.eqb c 65532) (hasObject t) end.
Fixpoint markedRows (xs:list SemanticProgram.ObservedRow) :=
 match xs with
 | []=>[]
 | x::rest=>let role:=SemanticProgram.shape x in
   let other:=markedRows rest in
   if """+skipBody+""" then other else x::other end.
Definition keepsRoles xs ys :=
 match markedRows xs,markedRows ys with
 | [],[]=>true | a,b=>SemanticProgram.matchesRows a b end.
Definition projectIncoming pure inputs outputs xs ys :=
 if andb (keepsTables pure inputs outputs) (keepsRoles xs ys)
 then (outputs,ys) else (inputs,xs).
"""
