"""One ordered span used by clipboard export and section installation.
The clipping expressions are lowered independently from the plain writer.
Input values are read from the actual iterator by DocumentCopy."""
if __package__:
    from .frames import methods, init, expect, returned, early, checked, expr, strip
    from .viewport import unique, editor_declaration, lower
    from .clipboardtransfer import strings
else:
    from frames import methods, init, expect, returned, early, checked, expr, strip
    from viewport import unique, editor_declaration, lower
    from clipboardtransfer import strings


def extract_clipboard_copy():
    m=methods('document/documentcopy.cpp','Markdown::(anonymous namespace)::DocumentCopy',
              dict(paragraph=5,selection=2,contents=4,install=3))
    m["isFormula"]=editor_declaration('../document/markdown.h','FormulaMeta::isFormula','FunctionDecl','isFormula',
                                      definition=True)["inner"][-1]["inner"]
    m["exportHtml"]=editor_declaration('../document/ruby.cpp','Ruby::toHtml','FunctionDecl','toHtml',
                                       definition=True)['inner'][-1]['inner']
    m.update(methods('editor/writingpage.h','WritingPage',dict(insertBodyFragment=2,selectionMime=2)))
    m.update(methods("document/ruby.cpp","Ruby::ClipboardHtml",dict(code=1,rows=3,write=1,inlineText=1,grid=1)))
    m["takeCodeLines"]=editor_declaration("../document/markdown.h","Markdown::takeCodeLines","FunctionDecl",
                        "takeCodeLines",definition=True)["inner"][-1]["inner"]
    return render(m)


def cut_term(x):
    if isinstance(x,str):
        return {"this.first":"at_", "this.end":"(at_+length text)",
                "other.first":"lo","other.end":"hi","a":"a","b":"b"}[x]
    op,*args=x
    if op==">":return cut_term(("<",args[1],args[0]))
    checked(op in ("if","<"),"unknown endpoint arithmetic")
    parts=list(map(cut_term,args))
    return "(if %s then %s else %s)"%tuple(parts) if op=="if" else "(Nat.ltb %s %s)"%tuple(parts)


def render(m):
    bounds=methods('document/logicalanchors.h','Logical::Span',dict(intersect=1,contains=1,empty=0))
    a,b,choose=bounds["intersect"]
    x,y=cut_term(expr(init(a,"a"))),cut_term(expr(init(b,"b")))
    test,accepted,miss=expr(choose["inner"][0])[1:]
    checked(accepted==("construct","Span",("fields","a","b")) and
            miss==("construct","Span",("fields","fieldDefault","fieldDefault")),"half-open cut")
    returned(unique(bounds["empty"]),(">=","this.first","this.end"))
    returned(unique(bounds["contains"]),("&&",("<=","this.first","pos"),("<","pos","this.end")))
    p=m["paragraph"]
    expect(p[1],("format.setObjectIndex",("-","1")))
    expect(p[4]["inner"][0],("&&","fresh",("!","merge")))
    expect(p[4]["inner"][1]["inner"][0],("cursor.setBlockFormat","format"))
    expect(p[4]["inner"][2]["inner"][0],("!","fresh"))
    run,span,cut,skip,units,style,_,item,_=p[6]["inner"][-1]["inner"]
    expect(init(run,"run"),("i.fragment",))
    expect(init(span,"extent"),("fields",("run.position",),("+",("run.position",),("run.length",))))
    expect(init(cut,"kept"),("if","cut",("extent.intersect",("*","cut")),"extent"))
    expect(skip["inner"][0],("kept.empty",))
    checked(skip["inner"][1]["kind"]=="ContinueStmt","empty intersection")
    expect(init(units,"units"),("kept.length",))
    expect(init(style,"style"),("run.charFormat",))
    loop=unique(x for x in item["inner"][1]["inner"] if x.get("kind")=="ForStmt")
    begin,_,bound,step,body=loop["inner"]
    expect(init(begin,"at"),"0")
    expect(bound,("<","at","units"))
    expect(step,("++","at"))
    expect(body["inner"][0],("cursor.insertImage","image",("placement.position",)))
    expect(unique(item["inner"][2]["inner"]),("cursor.insertText",((("run.text",),"mid"),
           ("-","kept.first",("run.position",)),"units"),"style"))
    sel=m["selection"]
    expect(init(sel[0],"cut"),((("selection.endpoints",),"ordered"),))
    visitor=strip(sel[4])["inner"]
    expect(visitor[0],"selection.visit")
    _,fields,body,_,edge=visitor[-1]["inner"][-1]["inner"]
    expect(body,("this.paragraph","target","b","fresh",("&","slice.text"),"default"))
    expect(edge,("=","separator","slice.separator"))
    expect(sel[5]["inner"][1],("target.insertBlock",("rect",),("rect",)))
    field=fields["inner"][1]["inner"]
    expect(init(field[2],"cell"),("table.cellAt",("b.position",)))
    checked(early(field[3],None)==("||",("||",("!",("cell.isValid",)),
          ("!",("rows.contains",("cell.row",)))),("!",("cols.contains",("cell.column",)))),"owned cell")
    checked([(q["name"],expr(q["inner"][0])) for q in field[5]["inner"]]==
          [("r",("-",("cell.row",),"rows.first")),("c",("-",("cell.column",),"cols.first"))],
          "selection-local field coordinates")
    expect(init(field[8],"dest"),("output.cellAt","r","c"))
    expect(field[11],("this.paragraph","write","b","initial",("&","slice.text"),"default"))
    expect(field[12],("target.setPosition",("+",("output.lastPosition",),"1"),"default"))
    emit=m["contents"][1]["inner"][-1]["inner"]
    put,reset,_,_=emit[1]["inner"][1]["inner"]
    expect(put,("this.paragraph","cursor",("it.currentBlock",),"fresh","nullptr","mergeFirst"))
    expect(reset,("=","mergeFirst",False))
    expect(emit[2],("=","mergeFirst",False))
    returned(m["contents"][-1],"cursor")
    q=m["insertBodyFragment"]
    expect(q[11],("this.beginReplacement","c"))
    expect(q[19],("operator=","c",("installContents","c","fragment","mergeFirst")))
    expect(q[22],("c.endEditBlock",))
    expect(q[24],("this.setTextCursor","c"))
    heads={("bodyLine","head"):"prose", ("verbatim","head"):"literal"}
    standalone=lower(expr(init(q[9],"standalone")),heads)
    merge=lower(expr(init(q[15],"mergeFirst")),{
        "standalone":"standalone","rich":"rich","joinTable":"join",
        ("!=",((("c.block",),"length"),),"1"):"occupied",("bodyLine",("c.block",)):"ordinary"})
    ruby=m["exportHtml"][1:]
    checked(early(m["exportHtml"][0],("write","doc"))=="fragment","no Qt paragraph wrapper on public HTML")
    start,_,loop,finish=m["takeCodeLines"]
    expect(init(start,"first"),"block")
    original,normalize,append,guard,advance=loop["inner"][-1]["inner"]
    expect(init(original,"text"),("normalized",("block.text",)))
    expect(normalize,((("text.replace","LineSeparator","10","default"),"replace"),"ParagraphSeparator","10","default"))
    expect(append,("lines.append",("text.split","10","default","default")))
    expect(guard["inner"][0],("!",("sameCodeBlock","first",("block.next",))))
    checked(guard["inner"][1]["kind"]=="BreakStmt","stop only at an owner boundary")
    expect(advance,("operator=","block",("block.next",)))
    returned(finish,"lines")
    lang,css,content,attrs,send=m["code"]
    expect(init(lang,"language"),((("b.blockFormat",),"stringProperty"),"BlockCodeLanguage"))
    expect(init(content,"body"),((("takeCodeLines","b"),"join"),"10"))
    checked(strings(send)==["<pre","><code",">","</code></pre>"],"one pre and one code envelope")
    # Check the complete concatenation including the absence of spaces,
    # leading LF, trailing LF and any second HTML encoding.
    def concat(n):
        n=strip(n)
        if n.get("kind")=="CXXOperatorCallExpr" and expr(n["inner"][0])=="operator+":
            return concat(n["inner"][1])+concat(n["inner"][2])
        if n.get("kind")=="StringLiteral":return strings(n)
        return [expr(n)]
    checked(concat(send["inner"][0])==["<pre",("style","css"),"><code","attr",">",
             ("body.toHtmlEscaped",),"</code></pre>"],"verbatim body")
    walk=m["rows"][8]["inner"]
    expect(walk[3],("operator=","b",("b.next",)))
    branch=walk[-1]["inner"][6]["inner"]
    expect(branch[0],("code","b"))
    close,emit,step=branch[1]["inner"]
    expect(close,("operator()","endProse"))
    expect(emit,("operator+=","out",("code","b")))
    checked(step["kind"]=="ContinueStmt","no second inline emission")
    row=m["inlineText"][5]["inner"][-1]["inner"]
    expect(init(row[4],"fixed"),("&&",("&&",("f.fontFixedPitch",),("!",("f.isImageFormat",))),
                                  ("!",("f.hasProperty","Reading"))))
    checked(strings(row[5])==["<code>","</code>"],"one inline code scope per run")
    checked(strings(m["write"][0])==['<html><head><meta charset="utf-8"></head><body><!--StartFragment-->',
          '<!--EndFragment--></body></html>'],"fragment boundaries")
    expect(init(ruby[16],"rank"),"0")
    _,guard,insert,_=ruby[17]["inner"][-1]["inner"]
    checked(early(guard,("operator()","exportHtml","doc"))==
           ("||",(">=","rank",("replacements.size",)),
             ("operator!=",("m.captured","1"),("number","rank","default"))),"numeric rank")
    expect(insert,("operator+=","result",(("replacements.at",("++","rank")),"html")))
    checked(early(ruby[18],("operator()","exportHtml","doc"))==
            ("!=","rank",("replacements.size",)),"all replacements consumed")
    formula=lower(expr(unique(m["isFormula"])["inner"][0]),{("f.isImageFormat",):"image",
             ("f.hasProperty","Source"):"hasSource"})
    return PROGRAM%(formula,x,y,cut_term(test),standalone,merge)


PROGRAM="""From Corelib Require Import Lists.ListDef.
Require Import EditRender.
Definition nativeFormula (image hasSource:bool):=%s.
Definition copied lo hi at_ (text:Text):=
 let a:=%s in let b:=%s in
 if %s then selected text (a-at_) (b-a) else [].
Definition borrow (prose literal rich join occupied ordinary:bool):=
 let standalone:=%s in %s.
Definition cellAt r c firstRow firstCol lastRow lastCol :=
 if andb (andb (Nat.leb firstRow r) (Nat.ltb r lastRow))
         (andb (Nat.leb firstCol c) (Nat.ltb c lastCol))
 then Some (r-firstRow,c-firstCol) else None.
Fixpoint substitute (eq:Text->Text->bool) (number:nat->Text)
     i (codes:list Text) (slots:list (Text*Text)) last:option Text:=
 match codes,slots with
 | [],[]=>Some last
 | v::t,(before,observed)::rest=>
   if eq observed (number i) then
    match substitute eq number (S i) t rest last with
    | Some tail=>Some (before++v++tail) |None=>None end
   else None
 | _,_=>None end.
"""
