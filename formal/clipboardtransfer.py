"""Clipboard transfer from explicit HTML tokens through one selection.
The HTML tokenizer, object identities and Qt callbacks are observations.
Rows are never supplied as a second input to the source action."""
import json
if __package__:
    from .frames import methods, init, expect, returned, checked, early, expr, strip, arrow
    from .viewport import editor_declaration, unique, walk, lower
else:
    from frames import methods, init, expect, returned, checked, early, expr, strip, arrow
    from viewport import editor_declaration, unique, walk, lower


def strings(stmt):
    return [json.loads(x['value'].removeprefix('u')) for x in walk(stmt) if x.get('kind')=='StringLiteral']


def symbol(s):
    return '('+''.join(str(ord(ch))+'::' for ch in s)+'[])'


def call(stmts,name):
    # Clang repeats a lambda body at its declaration and call operator.
    nodes={n["id"]:n for stmt in stmts for n in walk(stmt) if n.get("kind")=="CallExpr" and
           any(d.get("referencedDecl",{}).get("name")==name for d in walk(n["inner"][0]))}
    return unique(nodes.values())


def ingress(m):
    # An opening inline element inside a pre belongs to that pre.
    opener=call(m["collect"],"opensCode")
    fn,close,pre,free,inline=strip(opener)["inner"]
    expect(close,"close")
    expect(free,("<","begin","0"))
    checked(strip(inline).get('opcode')=='||',"explicit inline code tags")
    keys=[]
    for n in (pre,*strip(inline)["inner"]):
        eq,key,name=strip(n)["inner"]
        expect(eq,"operator==")
        expect(key,"key")
        keys.append(unique(strings(name)))
    checked(keys==["pre","code","tt"],"explicit roles")
    key,agreement,decision=m["header"]
    expect(init(key,"key"),("languageKey","name"))
    returned(decision,("caption","one","clean","separate",("&&",("!",("name.isEmpty",)),
                     ("!",("name.contains","10","default"))),("!",("explicitLabel.isEmpty",)),
                     ("!",("key.isEmpty",)),"agrees"))
    title=call(m["collect"],"header")
    expect(title,("header","caption","label",("==","codeCount","1"),"clean","separate"))
    sourceLines=call(m["collect"],"lineBefore")
    expect(sourceLines,("lineBefore","boundary",("!",("raw.isEmpty",)),
        ("||",("raw.endsWith","10","default"),("raw.endsWith","13","default")),
        ("||",("text.startsWith","10","default"),("text.startsWith","13","default"))))
    installed=m["install"]
    expect(installed[1],("cursor.setPosition","slot.start","default"))
    expect(installed[2],("cursor.setPosition","slot.end","KeepAnchor"))
    role,branch=installed[3]["inner"]
    expect(role,("!","part.fenced"))
    face,mark,put,end=branch["inner"]
    expect(init(face,"face"),("textFormat",("cursor.charFormat",)))
    expect(mark,("codeFace","face"))
    expect(put,("cursor.insertText",((("construct","QString","part.text"),"replace"),"10","LineSeparator","default"),"face"))
    returned(end,None)
    expect(installed[7],("codeFace","face"))
    expect(installed[8],("cursor.removeSelectedText",))
    expect(installed[9],("cursor.setBlockFormat","style"))
    expect(installed[10],("cursor.setBlockCharFormat","face"))
    append,write,step=installed[-1]["inner"][-1]["inner"]
    expect(append["inner"][0],("!","first"))
    expect(append["inner"][1],("cursor.insertBlock","style","face"))
    expect(write,("cursor.insertText",("line.toString",),"face"))
    expect(step,("=","first",False))
    expect(m['codeFace'][0],("format.setFontFixedPitch",True))
    returned(m["read"][-1],("materialize","doc","html","blocks"))
    read=m["read"][:2]+m["materialize"]
    expect(init(read[1],"blocks"),("collect","html"))
    expect(init(read[3],"marker"),("reserve","Clipboard","html"))
    expect(read[8],("readHtml","doc","masked"))
    test=call(read,"fitsSlot")
    _,token,field,block,head,tail=strip(test)["inner"]
    expect(token,((((("construct","QStringView","text"),"sliced"),"at"),"startsWith"),"token","default"))
    expect(field,("operator==","claim.field","field"))
    expect(block,"claim.fenced")
    expect(head,("==","at","0"))
    expect(tail,("==",("token.size",),("-",("text.size",),"at")))
    checked(early(read[-3],("discard","doc"))==("!=",("sites.size",),("blocks.size",)),
            "no partial transfer")
    start,_,cond,_,install=read[-2]["inner"]
    expect(init(start,"i"),("sites.size",))
    expect(cond,(">",("--","i"),"0"))
    expect(install,("install","doc",("sites.at","i"),("blocks.at","i")))
    returned(read[-1],("||",("delivered","doc","sites","blocks"),("discard","doc")))
    returned(unique(m["matches"]),("compatibleCode","claim.fenced","fenced",("operator==","claim.field","field"),
             ("operator==","claim.text","text"),("!",("claim.language.isEmpty",)),
             ("operator==","claim.language","language")))
    returned(m["formatted"][-1],("if",("==","rank",("blocks.size",)),"markdown",("rect",)))
    return keys


def publication(m):
    # One cursor, one detached selection and the same committed interval
    # for source, history and presentation.
    s=m["selectionMime"]
    expect(init(s[2],"range"),"c")
    expect(init(s[3],"selection"),("this.selectionPlainText","range"))
    expect(s[14],("copySelection","fc","range"))
    checked(early(s[15],"mime")==("!",("range.current","doc")),"current before exposure")
    commit=m["commitFragment"]
    checked(early(commit[0],None)==("!",("grant.current",)),"current before encoding")
    expect(init(commit[3],"annotated"),("&&","structural","this.automaticReading"))
    guard,block=commit[4]["inner"]
    expect(guard,"structural")
    expect(init(commit[2],"structural"),("&&",("this.pasteSourceRows.operator bool",),("||",(">",("fragment.blockCount",),"1"),
           ("!",("bodyLine",("fragment.begin",))))))
    _,wire,write=block["inner"]
    expect(init(wire,"spelling"),("writeInsertedFrames",("fragment.begin",),("fragment.lastBlock",),"this.pureMarkdown"))
    checked(early(write,None)==("&&",("!",("spelling.isEmpty",)),
            ("operator()","this.pasteSourceRows","grant","spelling",("&","fragment"))),"same input authority")
    steps=m["pasteSourceRows"]
    expect(init(steps[14],"basis"),"this.committed")
    p=steps[:14]+steps[15:]
    checked(early(steps[28],False)==("||",("!",("change.operator bool",)),("&&","fragment",
           ("!",("keepsStructure",("*","fragment"),("operator*",arrow("change","document")),
                 "this.page.pureMarkdown")))),"direct route keeps every detached table")
    expect(p[20]["inner"][0],"fragment")
    fields,tableTail,left,right=p[20]["inner"][1]["inner"]
    checked([(x["name"],expr(x["inner"][0])) for x in fields["inner"]]==
            [("head",("fragment.begin",)),("tail",("fragment.lastBlock",))],"two boundaries")
    prior=("tail.previous",)
    checked(early(tableTail,False)==("deferTail",("==",("tail.length",),"1"),("bodyLine","tail"),
           ("<","to",(arrow("z","raw"),"last")),
           ("&&",((prior,"isValid"),),((("construct","QTextCursor",prior),"currentTable"),))),
           "terminal owner before direct publication")
    lf=[]
    for node,cut,b,side in (
        (left,(">","from",(arrow("a","raw"),"first")),"head","prepend"),
        (right,("<","to",(arrow("z","raw"),"last")),"tail","append")):
        test,edge=node["inner"]
        expect(test,("splitBlock",cut,("bodyLine",b),("==",(b+".length",),"1")))
        fn,value=strip(edge)["inner"]
        expect(fn,"payload."+side)
        lf.append(unique(strings(value)))
    checked(lf==["\n\n","\n\n"],"two physical line endings")
    expect(p[30]["inner"][1],("operator=","payload",("operator+",("operator+",arrow("site","leading"),"payload"),
                                                                   arrow("site","trailing"))))
    expect(p[33],("this.page.history.markSerialized","previous"))
    expect(p[40],("this.page.history.markSerialized",("version","this.committed")))
    check,answer=m["current"]
    expect(init(check,"live"),("this.owner.lock",))
    returned(answer,("&&",("live.operator bool",),("publishable",True,True,"this.revision",arrow("live","revision"))))
    return lf[0]


def extract_clipboard_transfer():
    m=methods('editor/webcode.h','Markdown::WebCode',
              dict(install=3,collect=1,formatted=2,read=2,materialize=3,matches=5,header=5,delivered=3,discard=1))
    m["codeFace"]=editor_declaration("../document/markdown.h","Markdown::codeFace","FunctionDecl","codeFace",
                                      definition=True)["inner"][-1]["inner"]
    m.update(methods("editor/writingpage.h","WritingPage",dict(selectionMime=2,commitFragment=3)))
    m.update(methods("editor/editor.h","Editor",dict(pasteSourceRows=3)))
    m.update(methods("document/edit.h","SourceEdit::Document::Observation",dict(current=0)))
    tags=ingress(m)
    lf=publication(m)
    return PROGRAM % tuple(symbol(x) for x in tags+[lf])+receipt(m)


PROGRAM="""From Corelib Require Import Lists.ListDef.
Require Import EditRender PasteProgram.
Require OwnerPath.
Definition startsCode close free tag :=
 opensCode close (OwnerPath.equal tag %s) free
           (orb (OwnerPath.equal tag %s) (OwnerPath.equal tag %s)).
Definition gap:Text:=%s.
Definition pad survives prose empty := if splitBlock survives prose empty then gap else [].
Record Field:=field { grid:nat; row:nat; column:nat }.
Definition address a b :=andb (andb (Nat.eqb (grid a) (grid b)) (Nat.eqb (row a) (row b)))
                                  (Nat.eqb (column a) (column b)).
Record Claim:=claim { owner:Field; fenced:bool; data:Text; language:Text }.
Definition agrees a b:=compatibleCode (fenced a) (fenced b) (address (owner a) (owner b))
    (OwnerPath.equal (data a) (data b)) (negb (Nat.eqb (length (language a)) 0))
    (OwnerPath.equal (language a) (language b)).
Fixpoint alternative expected actual :=
 match expected,actual with
 | [],[]=>true
 | a::t,b::u=>andb (agrees a b) (alternative t u)
 | _,_=>false end.
Record Site:=site { location:Field; tag:Text; head:bool; tail:bool; fromUnit:nat; pastUnit:nat }.
Definition fits (token:nat->Text) i c s :=fitsSlot (OwnerPath.equal (tag s) (token i))
  (address (owner c) (location s)) (fenced c) (head s) (tail s).
Fixpoint accept (token:nat->Text) i claims sites :=
 match claims,sites with
 | [],[]=>true
 | c::cs,s::ss=>andb (fits token i c s) (accept token (S i) cs ss)
 | _,_=>false end.
Inductive Region := Outside (content:Text) | Pending (where_:Site) | Installed (value:Claim).
Definition installed c s :=claim (location s) (fenced c) (data c)
                                (if fenced c then language c else []).
Fixpoint reverseInstall (xs:list Claim) (parts:list Region) :=
 match parts with
 | []=>[]
 | Pending s::t=>match xs with []=>parts|c::cs=>
     let rest:=reverseInstall cs t in Installed (installed c s)::rest end
 | p::t=>p::reverseInstall xs t end.
"""


def receipt(m):
    clear,reject=m["discard"]
    expect(clear,("doc.clear",))
    returned(reject,False)
    items=m["materialize"][9]["inner"][-1]["inner"][-1]["inner"][1]["inner"]
    expect(init(items[2],"rank"),("sites.size",))
    expect(items[-2],("=","scan",("+","at",("token.size",))))
    expect(items[-1],("sites.append",("fields",("+",("b.position",),("construct","int","at")),
                      ("+",("b.position",),("construct","int","scan")))))
    for index in (3,6):
        returned(items[index]["inner"][1],("discard","doc"))
    rank,shift,fields,loop,result=m["delivered"]
    expect(init(rank,"rank"),"0")
    expect(init(shift,"shift"),"0")
    field,limits,iterator,row,scan=loop["inner"][-1]["inner"]
    expect(init(field,"field"),("fields.locate","b"))
    expect(scan["inner"][0],("<","rank",("blocks.size",)))
    w=scan["inner"][1]["inner"]
    expect(init(w[0],"part"),("blocks.at","rank"))
    expect(init(w[1],"site"),("sites.at","rank"))
    expect(init(w[2],"start"),("+","site.start","shift"))
    expect(w[3]["inner"][0],(">","start","stop"))
    checked(early(w[4],False)==("||",("<","start","first"),("!",("operator==","part.field","field"))),
            "same site and actual cell")
    expect(w[5],("+=","shift",("-",("part.text.size",),("-","site.end","site.start"))))
    expect(w[6],("++","rank"))
    expect(w[7]["inner"][0],"part.fenced")
    rejected=lower(early(w[7]["inner"][1]["inner"][0],False),{
        ("!=","start","first"):"(negb (Nat.eqb start (origin b)))",
        ("code","b"):"(isBlock b)",("sameCodeBlock","b",("b.previous",)):"(continued b)",
        ("operator!=",((("b.blockFormat",),"stringProperty"),"BlockCodeLanguage"),"part.language"):
           "(negb (OwnerPath.equal (observedLabel b) (language c)))",
        ("operator!=",((("takeCodeLines","b"),"join"),"10"),"part.text"):
           "(negb (OwnerPath.equal (observedText b) (data c)))"})
    checked(early(w[8],False)==("||",("code","b"),(">",("part.text.size",),("-","stop","start"))),
            "inline code fits a physical row")
    expect(w[9]["inner"][1],("operator=","row",((("b.text",),"replace"),"LineSeparator","10","default")))
    checked(early(w[10],False)==("||",("!=",("row.size",),("-","stop","first")),
             ("operator!=",((("construct","QStringView","row"),"sliced"),("-","start","first"),
             ("part.text.size",)),"part.text")),"read exact post-edit slice")
    expect(init(w[11],"end"),("construct","int",("+","start",("part.text.size",))))
    expect(init(w[12],"covered"),("construct","int","start"))
    visit,body=w[13]["inner"]
    expect(visit,("&&",("!",("it.atEnd",)),("<","covered","end")))
    run,past,skip,guard,update,advance=body["inner"]
    expect(init(run,"run"),("it.fragment",))
    expect(init(past,"past"),("+",("run.position",),("run.length",)))
    expect(skip["inner"][0],("<=","past","covered"))
    checked(skip["inner"][1]["inner"][-1]["kind"]=="ContinueStmt","skip fully covered runs")
    bad=lower(early(guard,False),{
        (">",("run.position",),"covered"):"(Nat.ltb covered (beginRun r))",
        ((("run.charFormat",),"isImageFormat"),):"(picture r)",
        ((("run.charFormat",),"fontFixedPitch"),):"(fixed r)"})
    expect(update,("=","covered",("qMin","past","end")))
    expect(advance["inner"][0],("<=","past","end"))
    checked(early(w[14],False)==("!=","covered","end"),"no missing suffix")
    returned(result,("==","rank",("blocks.size",)))
    return RECEIPT%(bad,rejected)


RECEIPT="""
Record Run:=run {beginRun:nat; pastRun:nat; picture:bool; fixed:bool}.
Definition reject covered r:=%s.
Fixpoint checkedRuns covered stop rs :=
 if Nat.ltb covered stop then
   match rs with
   | []=>false
   | r::t=>if Nat.leb (pastRun r) covered then checkedRuns covered stop t
           else if reject covered r then false
                else checkedRuns (Nat.min (pastRun r) stop) stop t end
 else Nat.eqb covered stop.
Record Observed:=observed {
 observedField:Field; origin:nat; endRow:nat; isBlock:bool; continued:bool;
 observedLabel:Text; observedText:Text; fragments:list Run
}.
Definition blockRejected start c b:=%s.
Definition delivered start c b :=
 andb (andb (Nat.leb (origin b) start) (Nat.leb start (endRow b)))
 (andb (address (owner c) (observedField b))
  (if fenced c then negb (blockRejected start c b) else
    andb (andb (negb (isBlock b)) (Nat.leb (length (data c)) (endRow b-start)))
     (andb (andb (Nat.eqb (length (observedText b)) (endRow b-origin b))
           (OwnerPath.equal (selected (observedText b) (start-origin b) (length (data c))) (data c)))
           (checkedRuns start (start+length (data c)) (fragments b))))).
(* shift = inserted - consumed, so no signed truncation in the model. *)
Definition relocated consumed inserted s :=fromUnit s+inserted-consumed.
Fixpoint verified consumed inserted cs slots observations :=
 match cs,slots,observations with
 | [],[],[]=>true
 | c::t,s::ss,b::bs=>
    andb (delivered (relocated consumed inserted s) c b)
      (verified (consumed+(pastUnit s-fromUnit s)) (inserted+length (data c)) t ss bs)
 | _,_,_=>false end.
"""
