"""Public clipboard projection. Data originates in the logical selection.
In particular the public file attachment and text/markdown share a writer,
and neither takes the serialized document or the private MIME flavor."""
import json
if __package__:
    from .frames import methods,init,expect,early,returned,checked,expr,strip
    from .viewport import editor_declaration,unique,walk
else:
    from frames import methods,init,expect,early,returned,checked,expr,strip
    from viewport import editor_declaration,unique,walk


def extract_public():
    m=methods('editor/publictext.h','ClipboardOutput::PublicText',
       dict(literal=1,span=3,code=1,formula=1,write=1,grid=1,blockCode=1,link=3,contents=1))
    m.update(methods('editor/writingpage.h','WritingPage',dict(selectionPlainText=1,selectionMime=2)))
    m.update(methods('editor/selectionmime.h','ClipboardOutput::Selection',dict(offerFiles=3)))
    m["markdown"]=editor_declaration("clipboardinput.h","ClipboardInput::markdown","FunctionDecl",
                                      "markdown",definition=True)["inner"][-1]["inner"]
    for name,src,ns in (("formatTable","sourceformat.cpp","SourceFormat"),("wrapEmphasis","markdown.h","Markdown"),
                        ("columnAlignment","markdown.h","Markdown")):
        m[name]=editor_declaration("../document/"+src,ns+"::"+name,"FunctionDecl",
                                   name,definition=True)["inner"][-1]["inner"]
    return lower(m)


def strings(n):
    return [json.loads(x["value"].removeprefix("u")) for x in walk(n) if x.get("kind")=="StringLiteral"]


def lower(m):
    decl,text,result=m["literal"]
    expect(init(decl,"result"),("defaultValue","QString"))
    guard,c=text["inner"][-1]["inner"]
    expect(guard["inner"][0],("escape",("c.unicode",)))
    expect(guard["inner"][1],("operator+=","result","92"))
    expect(c,("operator+=","result","c"))
    returned(result,"result")
    s=m["code"]
    checked(early(s[0],("defaultValue","QString"))==("source.isEmpty",),"empty code")
    checked([expr(n["inner"][0]) for n in s[1]["inner"]]==["0","1"],"initial width")
    expect(init(s[2],"spaces"),True)
    ticks,width,space=s[3]["inner"][-1]["inner"]
    expect(ticks,("=","ticks",("if",("operator==","c","96"),("+","ticks","1"),"0")))
    expect(width,("=","width",("qMax","width",("+","ticks","1"))))
    expect(space,("&=","spaces",("operator==","c","32")))
    edge=lambda f,c:("operator==",("source."+f,),c)
    expect(init(s[4],"pad"),("pad",edge("front","96"),edge("back","96"),
           ("&&",edge("front","32"),edge("back","32")),"spaces"))
    checked([expr(x) for x in init(s[5],"marker")["inner"]]==["width","96"],"run length")
    expect(init(s[6],"content"),("source.toString",))
    returned(s[7],("if","pad",("operator+",("operator+",("operator+",("operator+","marker","32"),"content"),"32"),"marker"),
           ("operator+",("operator+","marker","content"),"marker")))
    src,display,edges,dollars,other,choice,one,two,plain=m["formula"]
    expect(init(src,"src"),("f.stringProperty","Source"))
    expect(init(display,"display"),("f.boolProperty","Display"))
    checked([expr(x) for x in init(edges,"edge")["inner"]]==[("if","display","2","1"),"36"],"dollar fence")
    expect(init(dollars,"dollars"),("operator+",("operator+","edge","src"),"edge"))
    cond,a,b=init(other,"slashes")["inner"]
    expect(cond,"display")
    for branch,opener,closer in [(a,"[","]"),(b,"(",")")]:
        checked(strings(branch)==[chr(92)+opener,chr(92)+closer],"backslash fence")
        expect(strip(strip(branch)["inner"][1])["inner"][2],"src")
    expect(init(choice,"choice"),("formula","display",("src.startsWith","36","default"),
        ("==",("close","dollars",("construct","int",("edge.size",)),True,"display"),("+",("edge.size",),("src.size",))),
        ("==",("close","slashes","2",False,"display"),("+","2",("src.size",)))))
    checked(early(one,"dollars")==("==","choice","Dollars") and early(two,"slashes")==("==","choice","Slashes"),
            "decide before serializing")
    returned(plain,"src")
    kind,switch,end=m["span"]
    expect(init(kind,"kind"),("classify",("face.isImageFormat",),("isFormula","face"),("face.fontFixedPitch",)))
    cases=[c["inner"] for c in switch["inner"][1]["inner"] if c["kind"]=="CaseStmt"]
    checked([expr(unique(x["inner"])) for x,_ in cases]==["TeX","Picture","Code","Text"],"all four cases")
    returned(cases[0][1],((("formula","face"),"repeated"),("text.size",)))
    returned(cases[1][1],((("operator+","33",("link",("literal",("face.stringProperty","ImageAltText")),
        ((("face.toImageFormat",),"name"),),("face.stringProperty","ImageTitle"))),"repeated"),("text.size",)))
    expect(cases[2][1],("operator=","text",("code","text")))
    expect(cases[3][1],("operator=","text",("literal","text")))
    returned(end,("wrapEmphasis","text",("&&",("!","heading"),(">=",("face.fontWeight",),"Bold")),
                  ("face.fontItalic",),("face.fontStrikeOut",)))
    url,angles,title,caption,build=m["link"]
    checked(strings(url)==["%3C","%3E","%0A","%0D"] and
            [x["value"] for x in walk(url) if x["kind"]=="CharacterLiteral"]==[60,62,10,13],"URL controls")
    expect(angles["inner"][0],("||",("||",("||",("href.isEmpty",),("href.contains","32","default")),
            ("href.contains","40","default")),("href.contains","41","default")))
    expect(angles["inner"][1],("operator=","href",("operator+",("operator+","60","href"),"62")))
    checked(strings(title)==[chr(92)*2,chr(92)+chr(34)] and strings(caption)==[" "+chr(34)] and
            strings(build)==["]("],"link projection")
    for name in ("link","span","grid","blockCode","write","contents"):
        for stmt in m[name]:
            for s in strings(stmt):
                checked("&" not in s and "guidance" not in s.lower(),"no private alphabet at "+name)
    expect(m["grid"][5]["inner"][-1],("lines.append",("row.join","9")))
    returned(m["grid"][6],("lines.join","10"))
    returned(m["blockCode"][-1],("operator+",("operator+",("operator+",("operator+",("operator+",
        "fence","lang"),"10"),("lines.join","10")),"10"),"fence"))
    returned(m["write"][-1],((("blocks.join","10"),"replace"),"LineSeparator","10","default"))
    selection=m["selectionMime"]
    expect(init(selection[5],"plain"),"selection.text")
    expect(init(selection[17],"internal"),("if","rich",((("write",("&","fragmentDoc")),"toUtf8"),),("rect",)))
    expect(init(selection[18],"original"),("if","rich",((("write",("&","fragmentDoc"),True,"default"),"toUtf8"),),("rect",)))
    private=init(selection[19],"addNative")["inner"][-1]["inner"][0]["inner"]
    expect(private[0],"rich")
    def assign(node,kind,value):
        dst,field,data=strip(node)["inner"]
        expect(dst,"mime.setData")
        checked(strings(field)==[kind],"mime type")
        expect(data,value)
    assign(private[1]["inner"][1],"application/x-guidance-rich","internal")
    assign(private[1]["inner"][2],"application/x-guidance-markdown","original")
    expect(init(selection[20],"markdown"),("if","rich",((("write","fragmentDoc"),"toUtf8"),),("rect",)))
    item=selection[29]["inner"][-1]["inner"][-1]["inner"][-1]["inner"]
    expect(init(item[3],"formula"),("isFormula","cf"))
    expect(item[4]["inner"][0],("&&","formula",("!=","target","Picture")))
    latex,put,next_=item[4]["inner"][1]["inner"][-3:]
    expect(init(latex,"latex"),((("formula","cf"),"repeated"),("frag.length",)))
    expect(put,("replacements.append",("fields",("frag.position",),("frag.length",),"text","latex")))
    checked(next_["kind"]=="ContinueStmt","no image export for formula text")
    expect(init(selection[35],"html"),("toHtml",("&","fragmentDoc"),True))
    expect(selection[36],("mime.setHtml","html"))
    assign(selection[37]["inner"][1],"text/markdown","markdown")
    expect(selection[34],("mime.setText","plain"))
    text=unique(x for row in m["selectionPlainText"] for x in walk(row) if x.get("kind")=="LambdaExpr")["inner"][-1]
    hit=unique(x for x in walk(text) if x.get("kind")=="IfStmt" and any(
        y.get("referencedDecl",{}).get("name")=="isFormula" for y in walk(x["inner"][0])))
    expect(hit["inner"][1]["inner"][0],("operator+=","result",((("formula","cf"),"repeated"),("-","to","from"))))
    other=hit["inner"][2]["inner"]
    expect(other[0],("cf.isImageFormat",))
    expect(other[1]["inner"][0],("operator+=","result",((((("cf.toImageFormat",),"stringProperty"),
           "ImageAltText"),"repeated"),("-","to","from"))))
    expect(other[2]["inner"][0],("operator+=","result",((("frag.text",),"mid"),
           ("-","from",("frag.position",)),("-","to","from"))))
    expect(text["inner"][-1]["inner"][1],("operator+=","result",("if",("selection.columnBreak","b"),"9","10")))
    public=unique(x for x in walk(m["offerFiles"][6]) if x.get("kind")=="CallExpr")
    expect(public,("write","fragment"))
    checked(strings(m["markdown"][0])==["application/x-guidance-rich","application/x-guidance-markdown"] and
            strings(m["markdown"][1])==["text/markdown"],"private first only for native paste")
    containers(m)
    return program


program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender SourceLex MathProgram MathScope FormulaWriterProgram FenceLexer.
Require PublicKernel FenceWriter.
Definition symbol c:Text:=if PublicKernel.escape c then 92::[c] else [c].
Definition literal text:=flat_map symbol text.
Definition choice m s:=PublicKernel.formula m (headIs (Nat.eqb 36) s)
  (atEnd true m s) (atEnd false m s).
Definition formula m s:=match choice m s with
 | PublicKernel.Dollars=>candidate true m s
 | PublicKernel.Slashes=>candidate false m s
 | PublicKernel.Bare=>s end.
Fixpoint measure (s:Text) ticks width :=
 match s with []=>width | c::t=>
 let next:=if Nat.eqb c 96 then ticks+1 else 0 in measure t next (Nat.max width (next+1)) end.
Definition edge c s:=headIs (Nat.eqb c) s.
Definition padding s:=PublicKernel.pad (edge 96 s) (edge 96 (reverseText s))
 (andb (edge 32 s) (edge 32 (reverseText s))) (negb (any (fun c=>negb (Nat.eqb c 32)) s)).
Definition code s:=let fence:=copies (measure s 0 1) 96 in
 if isEmpty s then [] else fence++(if padding s then 32::s++[32] else s)++fence.
Fixpoint repeat (s:Text) n:=match n with 0=>[] | S k=>s++repeat s k end.
Definition uriByte c:Text:=match c with
 |60=>37::51::[67]|62=>37::51::[69]|10=>37::48::[65]|13=>37::48::[68]|_=>[c] end.
Definition titleByte c:Text:=if orb (Nat.eqb c 92) (Nat.eqb c 34) then 92::[c] else [c].
Definition url path:=
 let raw:=flat_map uriByte path in
 if orb (isEmpty raw) (any (fun c=>orb (Nat.eqb c 32) (orb (Nat.eqb c 40) (Nat.eqb c 41))) raw)
 then 60::raw++[62] else raw.
Definition tooltip caption:=match caption with []=>[]|_=>32::34::flat_map titleByte caption++[34] end.
Definition link text path title := 91::text++93::40::url path++tooltip title++[41].
Definition label path alt caption :=33::link (literal alt) path caption.
Definition emit image eq mono display s path alt caption count :=
 match PublicKernel.classify image eq mono with
 | PublicKernel.TeX=>repeat (formula display s) count
 | PublicKernel.Picture=>repeat (label path alt caption) count
 | PublicKernel.Code=>code s | PublicKernel.Text=>literal s end.
Definition clipped (text:Text) pos first past :=
 let lo:=Nat.max first pos in let hi:=Nat.min past (pos+length text) in
 if Nat.ltb lo hi then selected text (lo-pos) (hi-lo) else [].
Definition plain (isMath image mode:bool) src alt value pos first past :=
 let part:=clipped value pos first past in
 if isMath then repeat (formula mode src) (length part)
 else if image then repeat alt (length part) else part.
Definition boundary (selected column:bool):Text:=
 if selected then if column then [9] else [10] else [].
Inductive Flavor:=Plain|Markdown|Html|Attachment|PrivateMarkdown|PrivateRich.
Definition offer (plain md html file source rich:Text) flavor:=
 match flavor with Plain=>plain|Markdown=>md|Html=>html|Attachment=>file
 |PrivateMarkdown=>source|PrivateRich=>rich end.
"""


def containers(m):
    block=m["contents"]
    checked(early(block[0],("b.text",))==("verbatim","b"),"literal row bypass")
    expect(init(block[1],"level"),((("b.blockFormat",),"headingLevel"),))
    expect(init(block[2],"result"),("defaultValue","QString"))
    first,_,more,_,loop=block[3]["inner"]
    expect(init(first,"it"),("b.begin",))
    expect(more,("!",("it.atEnd",)))
    face,address,linked,label,group,put=loop["inner"]
    expect(init(face,"f"),((("it.fragment",),"charFormat"),))
    checked([expr(x["inner"][-1]) for x in address["inner"]]==[("f.anchorHref",),("f.toolTip",)],"link data")
    expect(init(linked,"active"),("linked","f"))
    expect(init(label,"label"),("defaultValue","QString"))
    body,again=group["inner"]
    value,advance,join,add,stop,update=body["inner"]
    expect(init(value,"text"),((("it.fragment",),"text"),))
    expect(advance,("operator++","it"))
    expect(join["inner"][0],("&&",("!",("it.atEnd",)),("!",("f.isImageFormat",))))
    next_,other,different,append,increment=join["inner"][1]["inner"]
    expect(init(next_,"next"),("it.fragment",))
    expect(init(other,"other"),("next.charFormat",))
    checked(different["inner"][1]["kind"]=="BreakStmt","format boundary never consumes the next run")
    expect(append,("operator+=","text",("next.text",)))
    expect(increment,("operator++","it"))
    expect(add,("operator+=","label",("span","f",("move","text"),(">","level","0"))))
    expect(stop["inner"][0],("||",("it.atEnd",),("!","active")))
    expect(update,("operator=","f",((("it.fragment",),"charFormat"),)))
    expect(again,("&&",("&&",("linked","f"),("operator==",("f.anchorHref",),"href")),
                        ("operator==",("f.toolTip",),"title")))
    expect(put,("operator+=","result",("if","active",("link","label","href","title"),"label")))
    expect(block[4]["inner"][1],("result.prepend",("operator+",("rect","level","35"),"32")))
    expect(block[5]["inner"][1],("result.prepend",("listPrefix","b","default","default")))
    checked(strings(block[6])==["---","---\n\n"],"divider")
    returned(block[7],"result")
    bold=m["wrapEmphasis"]
    expect(init(bold[0],"inner"),((("construct","QStringView","text"),"trimmed"),))
    expect(init(bold[2],"start"),("-",("inner.data",),("text.constData",)))
    checked([expr(x) for x in init(bold[3],"stars")["inner"]]==[("+",("if","bold","2","0"),("construct","int","italic")),"42"]
            and strings(bold[4])==["~~",""],"style punctuation")
    begin,end=expr(bold[7]),expr(bold[8])
    def chain(s):
        if s[0]=="result.append":return [s[1]]
        checked(s[0][1]=="append","append chain")
        return chain(s[0][0])+[s[1]]
    view=("construct","QStringView","text")
    checked(chain(begin)+chain(end)==[((view,"left"),"start"),"deletion","stars","inner","stars","deletion",
        ((view,"mid"),("+","start",("inner.size",)),"default")],"wrapper leaves the trimmed ends outside")
    returned(bold[9],"result")
    append=m["write"][1]["inner"][-1]["inner"][0]["inner"]
    expect(append[2]["inner"][0],("blocks.append",("grid","table")))
    expect(append[2]["inner"][1],("operator=","b",((("table.lastCursorPosition",),"block"),)))
    code,listing,prose=append[3]["inner"]
    expect(code,("code","b"))
    expect(listing["inner"][0],("blocks.append",("blockCode","b")))
    text,depth,quote,output=prose["inner"]
    expect(init(text,"text"),("contents","b"))
    expect(init(depth,"depth"),((("b.blockFormat",),"intProperty"),"BlockQuoteLevel"))
    checked(strings(quote)==["> "],"quote prefix")
    expect(output,("blocks.append","text"))
    lang=m["blockCode"]
    expect(init(lang[0],"lang"),((((((("block.blockFormat",),"stringProperty"),"BlockCodeLanguage"),"simplified"),),"section"),"32","0","0","default"))
    expect(init(lang[1],"tilde"),("lang.contains","96","default"))
    expect(lang[2]["inner"][0],("&&","tilde",("lang.startsWith","126","default")))
    expect(lang[2]["inner"][1],("lang.prepend","32"))
    expect(init(lang[3],"lines"),("takeCodeLines","block"))
    expect(init(lang[4],"width"),"3")
    expect(lang[5]["inner"][1]["inner"][0]["inner"][-1],"lines")
    expect(lang[5]["inner"][-1],("=","width",((("read","line"),"enclosingWidth"),"tilde","width")))
    checked([expr(x) for x in init(lang[6],"fence")["inner"]]==["width",("if","tilde","126","96")],"fence")
    grid=m["grid"]
    expect(init(grid[1],"portable"),True)
    row,columns,finish=grid[2]["inner"][-1]["inner"]
    cell,fields,guard,field,possible,push=columns["inner"][-1]["inner"]
    expect(init(cell,"cell"),("table.cellAt","r","col"))
    expect(guard["inner"][0],("&&",("==",("cell.row",),"r"),("==",("cell.column",),"col")))
    last,walk_=guard["inner"][1]["inner"]
    expect(init(last,"last"),((("cell.lastCursorPosition",),"block"),))
    loop,done=walk_["inner"][-1]["inner"]
    expect(loop,("fields.append",("if",("code","b"),("code",("b.text",)),("contents","b"))))
    expect(done["inner"][0],("operator==","b","last"))
    expect(init(field,"field"),("fields.join","10"))
    no=lambda x:("!",("field.contains",x,"default"))
    expect(possible,("&=","portable",("&&",("&&",no("124"),no("10")),no("LineSeparator"))))
    expect(push,("row.append","field"))
    expect(finish,("rows.append","row"))
    checked(early(grid[3],("formatTable","rows",("columnAlignment","table"),
            ("defaultValue","const QString"),("defaultValue","const QHash<int, QString>")))=="portable",
            "formatTable receives no private literal row overrides")
    table=m["formatTable"]
    alt,line,fields,put,separator=table[3]["inner"][-1]["inner"]
    expect(alt["inner"][0],("literal.contains","r"))
    expect(init(line,"line"),("operator+","indent","124"))
    align,value,gap,left,append=fields["inner"][-1]["inner"]
    expect(init(value,"cell"),("operator[]",("operator[]","rows","r"),"c"))
    expect(init(gap,"gap"),("-",("operator[]","widths","c"),("width","cell")))
    plus,dst,rhs=strip(append)["inner"]
    expect(plus,"operator+=")
    expect(dst,"line")
    expect(strip(rhs)["inner"][1],("operator+",("operator+",("operator+","32",("rect","left","32")),"cell"),
            ("rect",("-","gap","left"),"32")))
    checked(strings(append)==[" |"],"column separator")
    expect(put,("operator<<","result","line"))
    expect(separator["inner"][0],("==","r","0"))
    bar,loop,push=separator["inner"][1]["inner"]
    expect(bar,("operator=","line",("operator+","indent","124")))
    run,front,back,put=loop["inner"][-1]["inner"]
    checked([expr(x) for x in init(run,"bar")["inner"]]==[("+",("operator[]","widths","c"),"2"),"45"],"separator run")
    expect(front["inner"][1],("operator=",("bar.front",),"58"))
    expect(back["inner"][1],("operator=",("bar.back",),"58"))
    expect(put,("operator+=","line",("operator+","bar","124")))
    expect(push,("operator<<","result","line"))
    returned(table[4],("result.join","10"))
    expect(m["columnAlignment"][1]["inner"][2],("<","col",("table.columns",)))
    expect(m["columnAlignment"][1]["inner"][-1]["inner"][-1],
           ("operator+=","result",("if",("marker.isNull",),("construct","QChar","45"),"marker")))
    clip=m["selectionPlainText"]
    body=clip[4]["inner"][-1]["inner"][-1]["inner"][4]["inner"][2]["inner"][0]["inner"][-1]["inner"]
    expect(init(body[1],"from"),("qMax","start",("frag.position",)))
    expect(init(body[2],"to"),("qMin","end",("+",("frag.position",),("frag.length",))))
    expect(body[3]["inner"][0],(">=","from","to"))
    expect(clip[5]["inner"][0],("&&",("selection.rectangular",),("result.endsWith","10","default")))
    expect(clip[5]["inner"][1],("result.chop","1"))
    expect(clip[6],("result.replace","LineSeparator","10","default"))
    mail=m["selectionMime"]
    cond,send=mail[8]["inner"]
    expect(cond,("||","this.linkPage",("&&",("!","rich"),("||",("!","oneImage"),("isFormula",("selectedObjectFormat","c"))))))
    expect(send["inner"][0],("mime.setText","plain"))
    returned(send["inner"][1],"mime")
    init_,_,cond,advance,replace=mail[32]["inner"]
    expect(init(init_,"it"),("replacements.crbegin",))
    expect(cond,("operator!=","it",("replacements.crend",)))
    expect(advance,("operator++","it"))
    field=lambda name:(("operator->","it"),name)
    position,end_,change=replace["inner"]
    expect(position,("fc.setPosition",field("position"),"default"))
    expect(end_,("fc.setPosition",("+",field("position"),field("length")),"KeepAnchor"))
    which,style,insert=change["inner"]
    expect(which,((field("text"),"isNull"),))
    expect(style,("fc.setCharFormat",field("format")))
    expect(insert,("fc.insertText",((("construct","QString",field("text")),"replace"),"10",
            "LineSeparator","default"),field("format")))


program+="""
(* Qt's split points and widths are unconstrained observations. Values
   originate in the selected text or a public property. No document wire,
   style sheet, object cache name for TeX, or private MIME data is input. *)
Definition labelsOnly (page rich single math:bool):=
 orb page (andb (negb rich) (orb (negb single) math)).
Fixpoint joined (sep:nat) (lines:list Text):Text:=
 match lines with []=>[]|x::xs=>x++match xs with []=>[]|_=>sep::joined sep xs end end.
Definition emphasis (bold italic struck:bool) first size (s:Text):=
 let stars:=copies ((if bold then 2 else 0)+(if italic then 1 else 0)) 42 in
 let mark:=if struck then 126::[126] else [] in
 if orb (Nat.eqb size 0) (negb (orb (orb bold italic) struck)) then s else
 firstn first s++mark++stars++selected s first size++stars++mark++skipn (first+size) s.
Record Part:=part {
 picture:bool; tex:bool; fixed:bool; display:bool; data:Text;
 path:Text; description:Text; caption:Text; instances:nat;
 heavy:bool; slant:bool; strike:bool; trimFirst:nat; trimSize:nat
}.
Definition formatted r:=
 let s:=emit (picture r) (tex r) (fixed r) (display r) (data r) (path r)
             (description r) (caption r) (instances r) in
 if picture r then s else emphasis (heavy r) (slant r) (strike r) (trimFirst r) (trimSize r) s.
Record Group:=group { linked:bool; dest:Text; title:Text; members:list Part }.
Definition grouped g:=
 let value:=flat_map formatted (members g) in
 if linked g then link value (dest g) (title g) else value.
Definition heading level:=match level with 0=>[] | _=>copies level 35++[32] end.
Definition divider (rule:bool) (text:Text):Text:=
 if rule then 45::45::45::(if isEmpty text then [] else 10::[10]) else [].
Definition contents level prefix rule gs:=
 let content:=prefix++heading level++flat_map grouped gs in divider rule content++content.
Inductive FieldBlock:=
 | Literal (s:Text)
 | CellCode (s:Text)
 | Body (level:nat) (listMarker:Text) (rule:bool) (groups:list Group).
Definition fieldBlock b:=match b with
 | Literal s=>s | CellCode s=>code s | Body n m r gs=>contents n m r gs end.
Record Field:=field { lead:bool; paragraphs:list FieldBlock; before:nat; after:nat; columnSpan:nat }.
Definition cell c:=if lead c then joined 10 (map fieldBlock (paragraphs c)) else [].
Definition padded c:=32::copies (before c) 32++cell c++copies (after c) 32++32::[124].
Definition rowText (portable:bool) row:=
 if portable then 124::flat_map padded row else joined 9 (map cell row).
Definition bar (x:nat*bool*bool):Text:=
 let '(w,l,r):=x in (if l then 58 else 45)::copies w 45++(if r then 58 else 45)::[124].
Definition grid (portable:bool) widths rows:=
 match rows with []=>[] | x::t=>
 joined 10 (rowText portable x::
   ((if portable then [124::flat_map bar widths] else [])++map (rowText portable) t)) end.
Definition wave info:=any (Nat.eqb 96) info.
Definition labelToken info :=
 if andb (wave info) (headIs (Nat.eqb 126) info) then 32::info else info.
Definition outer info rows :=
 copies (FenceWriter.measureWidth (wave info) 3 rows) (if wave info then 126 else 96).
Inductive Block:=
 | Prose (depth:nat) (value:FieldBlock)
 | Listing (info:Text) (lines:list Text)
 | Table (portable:bool) (widths:list (nat*bool*bool)) (rows:list (list Field)).
Definition render b:=match b with
 | Prose d f=>repeat (62::[32]) d++fieldBlock f
 | Listing info lines=>let fence:=outer info lines in
    fence++labelToken info++10::joined 10 lines++10::fence
 | Table p ws matrix=>grid p ws matrix end.
Definition lineSep:=8232.
Definition newline c:=if Nat.eqb c lineSep then 10 else c.
Definition export bs:=map newline (joined 10 (map render bs)).
Record Piece:=piece {
 raw:Text; mathSource:Text; alt:Text; isMath:bool; isImage:bool; large:bool; offset:nat
}.
Definition partText first past r:=
 plain (isMath r) (isImage r) (large r) (mathSource r) (alt r) (raw r) (offset r) first past.
Record Slice:=slice {
 literalRow:bool; literalUnits:Text; pieces:list Piece; lo:nat; hi:nat; sep:bool; tab:bool
}.
Definition exposed b:=
 (if literalRow b then literalUnits b else flat_map (partText (lo b) (hi b)) (pieces b))++
 boundary (sep b) (tab b).
Fixpoint chop (s:Text):Text:=match s with
 | []=>[]| x::t=>match t with []=>if Nat.eqb x 10 then [] else [x]|_=>x::chop t end end.
Definition plainText (rect:bool) slices:=let s:=flat_map exposed slices in map newline (if rect then chop s else s).
Definition lineBreak c:=if Nat.eqb c 10 then lineSep else c.
Definition publicObject r:=map lineBreak (repeat (formula (large r) (mathSource r)) (length (raw r))).
Definition htmlUnits r:=if isMath r then publicObject r else raw r.
Fixpoint prepareHtml (items:list Piece) start (wire:Text):Text:=
 match items with []=>wire | h::t=>
 let more:=prepareHtml t (start+length (raw h)) wire in
 if isMath h then splice more start (length (raw h)) (publicObject h) else more end.
"""
