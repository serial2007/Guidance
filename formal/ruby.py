"""Lower the observed opening byte, the annotation/label emission order,
the bounded group walk, and removal of the two keys in one Qt block."""
import json
if __package__:
    from .frames import methods,init,expect,early,returned,checked,expr,strip
    from .viewport import editor_declaration,unique,walk
    from .styledwire import parts
else:
    from frames import methods,init,expect,early,returned,checked,expr,strip
    from viewport import editor_declaration,unique,walk
    from styledwire import parts


def extract_readings():
    m=methods('document/ruby.cpp','Ruby::TagEvents',dict(read=1,observe=3))
    for name in ('markup','prepare','restore','continuesReading','startsReading'):
        m[name]=editor_declaration('../document/ruby.cpp','Ruby::'+name,'FunctionDecl',name,definition=True)['inner'][-1]['inner']
    m["spanContent"]=editor_declaration('../document/markdown.h','Markdown::spanContent','FunctionDecl',
                                     'spanContent',definition=True)['inner'][-1]['inner']
    return lower(m)


def lower(m):
    offset,guard,put=m["observe"]
    addresses=init(offset,"offset")
    checked(addresses.get("opcode")=="-" and
            [expr(unique(n["inner"])) for n in addresses["inner"]]==["p",("this.bytes.data",)],"observed byte")
    expect(init(guard,"inside"),("addressed","offset","n",("this.bytes.size",)))
    expect(put["inner"][0],("markup",("==","kind","MD_TEXT_HTML"),"inside",
           ("&&","inside",("==",("this.bytes.at","offset"),"60"))))
    expect(put["inner"][1],("this.heads.setBit",("construct","qsizetype","offset")))
    r=m["read"]
    expect(init(r[1],"raw"),("encode","source"))
    expect(r[5],("=","parser.flags","readerFlags"))
    callback=unique(x for x in walk(r[8]) if x["kind"]=="LambdaExpr")["inner"][-1]["inner"]
    checked([expr(x) for x in callback[0]["inner"][1:]]==["kind","p","n"] and
            callback[0]["inner"][0]["name"]=="observe","actual text event")
    checked(early(r[9],"result")==("md_parse",("raw.constData",),("construct","MD_SIZE",("raw.size",)),
                                  ("&","parser"),("&","index")),"successful parser call")
    expect(init(r[10],"column"),"0")
    start,_,bound,step,body=r[11]["inner"]
    expect(init(start,"i"),"0")
    expect(bound,("<","i",("raw.size",)))
    expect(step,("++","i"))
    byte,skip,head,inc=body["inner"]
    expect(unique(init(byte,"c")["inner"]),("raw.at","i"))
    expect(skip["inner"][0],("==",("&","c","192"),"128"))
    checked(skip["inner"][1]["kind"]=="ContinueStmt","only lead bytes")
    expect(head["inner"][0],("index.heads.testBit","i"))
    expect(head["inner"][1],("result.setBit","column"))
    expect(inc,("+=","column",("if",(">=","c","240"),"2","1")))
    returned(r[-1],"result")
    p=m["prepare"]
    expect(init(p[2],"tags"),("read","source"))
    a=p[8]["inner"][-1]["inner"][1]["inner"][-1]["inner"]
    expect(init(a[0],"at"),("+",("-",("line.data",),("source.constData",)),("tag.capturedStart","default")))
    expect(a[1]["inner"][0],("!",("tags.testBit","at")))
    checked(a[1]["inner"][1]["kind"]=="ContinueStmt","skip competing owners")
    expect(init(a[2],"body"),("tag.captured","2"))
    expect(init(a[3],"css"),("styleOf",("tag.captured","1")))
    expect(init(a[4],"first"),("notes.size",))
    pair=a[7]["inner"][1]["inner"]
    expect(init(pair[0],"m"),("pair.match","body","pos","NormalMatch","AnchorAtOffsetMatchOption"))
    expect(init(pair[2],"reading"),("m.capturedView","3"))
    expect(init(pair[3],"text"),("if",("reading.contains","60","default"),
           ("textUnits",((("fromHtml",("reading.toString",),"default"),"toRawText"),),"Content"),
           ("decodeEntities","reading")))
    expect(pair[5]["inner"][1]["inner"][0],("operator=","key",("operator+",("operator+","marker",
        ("number",("notes.size",),"default")),"marker")))
    expect(pair[5]["inner"][1]["inner"][1],("notes.append",("fields","text",("styleOf",("m.captured","2")))))
    expect(init(pair[6],"base"),("m.captured","1"))
    expect(pair[8],("operator+=","replacement",("operator+",("operator+","key","base"),"key")))
    expect(pair[9],("=","pos",("m.capturedEnd","default")))
    expect(a[8]["inner"][0],("!=","pos",("body.size",)))
    expect(a[8]["inner"][1]["inner"][0],("notes.resize","first"))
    checked(a[8]["inner"][1]["inner"][1]["kind"]=="ContinueStmt","atomic annotation batch")
    expect(a[10],("operator+=","output","replacement"))
    grouped=m["markup"]
    key,guard=m["continuesReading"]
    expect(init(key,"id"),("first.property","Group"))
    returned(guard,("continues",("id.isValid",),("operator==",("next.property","Group"),"id"),
        ("next.hasProperty","Reading"),("operator==",("next.property","Reading"),("first.property","Reading")),
        ("operator==",("next.property","Style"),("first.property","Style"))))
    position,fmt,reading,start,tail=m["startsReading"]
    checked(early(position,False)==("!=","offset","at") and
            early(reading,False)==("!",("f.hasProperty","Reading")) and
            early(start,True)==("!","offset"),"check first authored position of group")
    expect(init(fmt,"f"),(((("it.fragment",),"charFormat"),)))
    returned(tail,("!",("continuesReading",((((("operator--","it"),"fragment"),),"charFormat"),),"f")))
    expect(init(grouped[4],"first"),True)
    init_,_,gate,step,loop=grouped[5]["inner"]
    expect(init(init_,"next"),"it")
    expect(gate,("!",("next.atEnd",)))
    expect(step,("operator++","next"))
    b=loop["inner"]
    expect(b[2]["inner"][0],("&&",("!","first"),("!",("continuesReading","format","cf"))))
    checked(b[2]["inner"][1]["kind"]=="BreakStmt","no bleed into a different reading")
    expect(b[3],("=","first",False))
    expect(b[6]["inner"][1],("operator=","text",("encode",("part.text",))))
    expect(b[9],("operator+=","label",("styleSpan","css","text")))
    expect(b[10],("operator+=","plain","text"))
    expect(b[11],("operator=","it","next"))
    expect(grouped[6]["inner"][0],"uniform")
    expect(grouped[6]["inner"][1],("operator=","label","plain"))
    attr=grouped[8]
    checked([json.loads(n["value"]) for n in walk(attr) if n["kind"]=="StringLiteral"]==[' style="','"'] and
            any(n.get("referencedDecl",{}).get("name")=="styleAttribute" for n in walk(attr)),
            "quoted reading style")
    opening,label,rt,style,end,reading,closing=parts(grouped[-1]["inner"][0])
    checked((label,style,reading)==("label","attr",("encode",("format.stringProperty","Reading"))),"reading payload")
    expect(init(m["spanContent"][-2],"text"),("encode","payload"))
    returned(m["spanContent"][-1],("wrapEmphasis","text","bold",("f.fontItalic",),("f.fontStrikeOut",)))
    x=m["restore"][4]["inner"][1]["inner"]
    expect(init(x[3],"end"),("doc.find","key","run","default"))
    expect(init(x[4],"valid"),("&&",("&&","ok",(">=","index","0")),("<","index",("notes.size",))))
    expect(init(x[5],"found"),("!",("end.isNull",)))
    expect(x[6]["inner"][0],("!",("attach","valid","found",("&&","found",("operator==",("end.block",),("run.block",))),
           ("run.selectionEnd",),("if","found",("end.selectionStart",),"0"))))
    checked(x[6]["inner"][1]["kind"]=="ContinueStmt","validate before either removal")
    checked([expr(t["inner"][-1]) for t in x[7]["inner"]]==[("run.selectionStart",),
            ("-",("end.selectionStart",),("run.selectionEnd",))],"inner length")
    checked([expr(n) for n in x[8:]]==[("end.removeSelectedText",),("run.removeSelectedText",),
            ("run.setPosition","start","default"),("run.setPosition",("+","start","count"),"KeepAnchor"),
            ("apply","run",("notes.at","index"),"default")],"remove later key first")
    return program % (opening,rt,end,closing)


program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender InlineProgram CallbackProgram ParserPositions ParserBytesProgram
 SourceLex AuthoringProgram StyledWireProgram HtmlFields ReadingKernel.
Definition opening : Text:=%s.
Definition rt : Text:=%s.
Definition greater : Text:=%s.
Definition closing : Text:=%s.
Definition candidate bytes i e:=
 match e with
 | Characters kind p n=>andb (Nat.eqb p i)
    (markup (match kind with HtmlText=>true|_=>false end) (addressed p n (length bytes))
            (headIs (Nat.eqb 60) (skipn p bytes)))
 | _=>false end.
Definition permitted bytes reply column:=
 match position (walk 0 bytes) column with
 | Some (p,_)=>andb (ok reply) (any (candidate bytes p) (delivered reply))
 | None=>false end.
Record Hint:=hint {visible:Text; note:Text; css:Text}.
Definition ruby h:=opening++visible h++rt++(match css h with
 | []=>[] | _=>styled (declarations [css h]) end)++greater++writeLabel (note h)++closing.
Definition paired (key base:Text):=key++base++key.
Definition publish (before base key after:Text) valid found block :=
 let a:=length before in let l:=a+length key in let z:=l+length base in
 let raw:=before++key++base++key++after in
 if attach valid found block l z then
    (splice (splice raw z (length key) []) a (length key) [],Some (a,a+(z-l)))
 else (raw,None).
Record Group:=group { id:option nat; reading:option Text; style:Text }.
Definition sameGroup a b:=
 match id a,id b,reading a,reading b with
 | Some i,Some j,Some r,Some s=>continues true (Nat.eqb i j) true (same r s) (same (style a) (style b))
 | _,_,_,_=>false end.
Fixpoint gather key_ (tail:list Group):list Group*list Group:=
 match tail with []=>([],[]) | g::rest=>if sameGroup key_ g then
 let '(members,leftover):=gather key_ rest in (g::members,leftover)
 else ([],tail) end.
"""
