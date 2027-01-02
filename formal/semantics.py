"""Explicit paragraph grants precede format changes. Values are taken
from the current owner, never from a text diff between two exports."""
import json
if __package__:
    from .frames import methods,init,expect,early,returned,checked,expr,arrow,strip,unique
    from .viewport import walk
else:
    from frames import methods,init,expect,early,returned,checked,expr,arrow,strip,unique
    from viewport import walk


def extract_semantics():
    m=methods('editor/paragraphcommand.h','Logical::ParagraphCommand',dict(bind=3,current=2,separate=2,spelling=1))
    m.update(methods('editor/editor.h','Editor',dict(writeSibling=2,writeParagraph=2,publishSlice=4,prepareParagraph=1,finishParagraph=1,list=2,task=0,typeBlockPrefix=1,typeTask=1,heading=1,blockStyle=2,planCell=4,verifyDraftLine=7,emphasisPatch=3)))
    m.update(methods("document/ownercomparison.h","Markdown::OwnerComparison",
                     dict(sameInlineContent=3,sameBlockRole=2,sameParagraphRole=2,continuesList=1)))
    m.update(methods("document/markdownblocks.h","Markdown::BlockWriter",dict(orderedToken=2,listPrefix=3,prefix=2,append=2)))
    return lower(m)


def cuts(m):
    null=("defaultValue","std::optional<ParagraphCommand>")
    deny,doc,begin,last,valid,build,loop,end=m["bind"]
    checked(early(deny,null)==("||",("cursor.isNull",),("cursor.hasComplexSelection",)),"linear owner")
    expect(init(doc,"doc"),("cursor.document",))
    expect(init(begin,"first"),("doc.findBlock",("cursor.selectionStart",)))
    expect(init(last,"last"),("doc.findBlock",("qMax",("cursor.selectionStart",),("-",("cursor.selectionEnd",),"1"))))
    checked(early(valid,null)==("||",("!",("first.isValid",)),("!",("last.isValid",))),"valid blocks")
    extent=lambda n:("-",("-",("doc.characterCount",),(n+".position",)),(n+".length",))
    checked(expr(init(build,"result"))[1:7]==("doc","raw","first","last",("first.position",),extent("last")),"capture both edges")
    start,_,test,next_,body=loop["inner"]
    expect(init(start,"b"),"first")
    expect(test,("b.isValid",))
    expect(next_,("operator=","b",("b.next",)))
    excluded,stop,blank,bind,item,whole,none,row,guard,contiguous,advance,done=body["inner"]
    checked(early(excluded,null)==("||",("||",("verbatim","b"),("horizontalRule","b")),
            ("!=",((("construct","QTextCursor","b"),"currentFrame"),),("doc.rootFrame",))),"exclude frames")
    expect(init(stop,"end"),("-",("+",("b.position",),("b.length",)),"1"))
    expect(blank["inner"][0],("&&",("&&",("operator==","first","last"),("==",("b.length",),"1")),("bodyLine","b")))
    slot,test,save,left,right,ok=blank["inner"][1]["inner"]
    point=arrow("blank","at")
    expect(init(slot,"blank"),("owners.blankSite","b","raw","default"))
    checked(early(test,null)==("||",("!",("blank.operator bool",)),("!",("grant",point,point,("raw.size",),True))),
            "bounded empty paragraph")
    expect(save,("operator=","result.cut",("fields",point,point)))
    expect(left,("operator=","result.leading",arrow("blank","leading")))
    expect(right,("operator=","result.trailing",arrow("blank","trailing")))
    returned(ok,"result")
    expect(init(bind,"bound"),("owners.lineAt",("b.position",)))
    expect(init(item,"item"),("if",("b.textList",),("owners.item","end"),("rect",)))
    owner=arrow("bound","body")
    expect(init(whole,"whole"),("&&",("&&",("&&",("bound.operator bool",),("!",arrow("bound","fence"))),
           ("==",(owner,"first"),("b.position",))),("==",(owner,"last"),"end")))
    checked(early(none,null)==("&&",("!","whole"),("!",("item.operator bool",))),"complete authorized row")
    expect(init(row,"row"),("if","whole",arrow("bound","raw"),("operator*","item")))
    checked(early(guard,null)==("!",("grant","row.first","row.last",("raw.size",),False)),"valid nonempty source")
    first,begin,prior=contiguous["inner"]
    expect(first,("operator==","b","first"))
    expect(begin,("=","result.cut.first","row.first"))
    deny,between=prior["inner"]
    checked(early(deny,null)==("<=","row.first","result.cut.last"),"disjoint")
    seed,_,stop,inc,issue=between["inner"]
    expect(init(seed,"i"),"result.cut.last")
    expect(stop,("<","i","row.first"))
    expect(inc,("++","i"))
    checked(early(issue,null)==("operator!=",("raw.at","i"),"10"),"only LF between owners")
    expect(advance,("=","result.cut.last","row.last"))
    checked(early(done,"result")==("operator==","b","last"),"last block")
    returned(end,null)
    returned(m["current"][1],("attached",("operator==","this.document","doc"),
           ("&&",("==",("this.basis.constData",),("raw.constData",)),("==",("this.basis.size",),("raw.size",))),
           ("==",("this.first.document",),"doc"),("==",("this.last.document",),"doc"),
           ("==",("this.first.position",),"this.start"),("==",extent("this.last"),"this.tail")))
    s=m["spelling"]
    expect(init(s[0],"value"),("writeOwner","this.first","this.last","pure"))
    checked(early(s[1],("operator+",("operator+","this.leading","value"),"this.trailing"))==
          ("==","this.cut.first","this.cut.last"),"zero-width owner")
    expect(s[2]["inner"][1],("value.prepend","10"))
    expect(s[3]["inner"][1],("value.append","10"))
    returned(s[4],"value")


def publish(m):
    for name,index,first,last,finish in [
        ("list",4,12,14,16),("heading",3,7,9,10),("task",3,11,14,15),
        ("blockStyle",6,11,13,14),("typeTask",5,11,18,22)]:
        s=m[name]
        prepare=("this.prepareParagraph","c")
        expect(init(s[index],"command"),("if","code",("rect",),prepare) if name=="blockStyle" else prepare)
        expect(s[first],("c.beginEditBlock",))
        expect(s[last],("c.endEditBlock",))
        expect(s[finish],("this.finishParagraph","command"))
    prefix=m["typeBlockPrefix"]
    expect(init(prefix[11],"command"),("if","fence",("rect",),("this.prepareParagraph","c")))
    expect(prefix[16],("c.beginEditBlock",))
    apply,end,*_=prefix[19]["inner"][1]["inner"]
    expect(apply,("applyListPrefix","c","match"))
    expect(end,("c.endEditBlock",))
    expect(prefix[21],("this.finishParagraph","command"))
    prep=m["prepareParagraph"]
    expect(prep[1]["inner"][0],"this.contentDirty")
    expect(prep[1]["inner"][1],("this.flushContent",False))
    expect(init(prep[3],"command"),("bind","cursor","this.markdown","this.bodyOwners"))
    expect(prep[4]["inner"][1],("this.page.history.markSerialized",("version","this.committed")))
    s=m["finishParagraph"]
    current=("!",(arrow("command","current"),("this.page.document",),"this.markdown"))
    missing,*s=s
    expect(missing["inner"][0],("!",("command.operator bool",)))
    dirty,done=missing["inner"][1]["inner"]
    expect(dirty["inner"][1]["inner"][-2],("=","this.contentDirty",True))
    expect(dirty["inner"][1]["inner"][-1],("this.draft.invalidate",))
    returned(done,None)
    checked(early(s[0],None)==current,"identity before export")
    expect(init(s[2],"revision"),("doc.revision",))
    expect(init(s[3],"wire"),(arrow("command","spelling"),"this.page.pureMarkdown"))
    start,stop=((arrow("command","cut"),key) for key in ("first","last"))
    expect(init(s[4],"old"),("this.markdown.mid",start,("-",stop,start)))
    expect(s[5]["inner"][0],("&&",("&&",("<",start,stop),("operator!=","old","wire")),
        ("this.replaysOwner",arrow("command","first"),arrow("command","last"),"old")))
    expect(s[5]["inner"][1],("operator=","wire","old"))
    checked(early(s[7],None)==("||",current,("!=","revision",("doc.revision",))),"identity after export")
    checked(early(s[8],None)==("!",("this.publishSlice",start,stop,"wire","rich")),"commit with original rank")
    expect(s[9],("this.draft.invalidate",))
    expect(s[10],("this.lastSwitch.reset",))
    expect(s[12],("=","this.sourceMatchesSnapshot",False))
    expect(s[13],("this.deferBodyExport","default","default","default"))
    expect(s[14],("this.page.history.markSerialized",("version","this.committed")))
    expect(s[15],("=","this.contentDirty",False))
    expect(s[16]["inner"][1],("operator()","this.edited",("this.serializedText","this.markdown"),"this.html"))


def sides(expr_):
    if expr_[0]=="||":
        return sides(expr_[1])+sides(expr_[2])
    return [expr_]


def roles(m):
    prev,joined=m["continuesList"]
    expect(init(prev,"previous"),("b.previous",))
    returned(joined,("&&",("&&",("b.textList",),("previous.isValid",)),
                     ("==",("b.textList",),("previous.textList",))))
    r=m["sameParagraphRole"]
    fields=sides(early(r[1],False))
    def keys(a,b):
        return [(((b+".property","Anchors"),"toStringList"),),("explicitParagraph",a,b,("blockKind",a))]+[(fun,a) for fun in ("sourceLine","literalTableRow","code","horizontalRule")]+[
            ("sameCodeBlock",a,(a+".previous",)),("continuesList",a),
            ("construct","bool",(a+".textList",)),(b+".headingLevel",),(b+".marker",),
            ("ownedBreak",a,b),(b+".intProperty","BlockQuoteLevel"),
            (b+".stringProperty","BlockCodeLanguage"),("paragraphStyle",a,"default")]
    checked([x[1] for x in fields]==keys("a","f") and [x[2] for x in fields]==keys("b","g") and
        all(x[0] in ("!=","operator!=") for x in fields),"paired structure comparisons")
    checked(early(r[2],False)==("!=",("f.indent",),("g.indent",)),"indentation")
    fmt=lambda b:(((b+".textList",),"format"),)
    prefix=lambda b:("listPrefix",b,"default","default")
    checked(early(r[3],False)==("&&",("a.textList",),("!",("list",("sameStyle",fmt("a"),fmt("b")),
                ("operator==",prefix("a"),prefix("b"))))),"visible ordinal is part of reuse")
    returned(r[4],True)
    r=m["sameBlockRole"]
    checked(early(r[0],False)==("!",("sameParagraphRole","a","b")),"paragraph before frame")
    checked(early(r[2],("==","left","right"))==("||",("!","left"),("!","right")),"frame presence")
    ends=("&&",("x.isValid",),("y.isValid",))
    for prop in ("row","column","rowSpan","columnSpan"):
        ends=("&&",ends,("==",("x."+prop,),("y."+prop,)))
    returned(r[4],ends)
    run=m["sameInlineContent"]
    count,size,code,offsets,positions,cursors,iters,walk_,done=run
    expect(init(count,"count"),("b.length",))
    checked(early(size,False)==("||",("<=","count","0"),("!=","count",("other.length",))),"same unit count")
    checked(early(code,False)==("&&",("code","b"),("operator!=",("fenceCss","b"),("fenceCss","other"))),"code properties")
    def declared(statement):
        return [(v["name"],expr(v["inner"][-1])) for v in statement["inner"]]
    checked(declared(offsets)==[("base",("b.position",)),("peer",("other.position",))] and
            early(positions,False)==("||",("<","base","0"),("<","peer","0")),"document positions")
    checked(declared(cursors)==[("left","0"),("right","0")] and
            declared(iters)==[("it",("b.begin",)),("jt",("other.begin",))],"start both streams")
    cond,block=walk_["inner"]
    expect(cond,("&&",("!",("it.atEnd",)),("!",("jt.atEnd",))))
    fragments,valid,units,bounds,formats,*rest=block["inner"]
    checked(declared(fragments)==[("a",("it.fragment",)),("d",("jt.fragment",))] and
            early(valid,False)==("||",("!",("a.isValid",)),("!",("d.isValid",))),"valid fragments")
    checked(declared(units)==[("x",("a.position",)),("y",("d.position",)),("n",("a.length",)),
            ("m",("d.length",))],"exact starts and widths")
    checked(sides(early(bounds,False))==[("<","x","base"),("<","y","peer"),("<=","n","0"),
            ("<=","m","0"),("!",("fragment","left",("-","x","base"),"n",("-","count","1"))),
            ("!",("fragment","right",("-","y","peer"),"m",("-","count","1")))],
            "both next intervals fit before either addition")
    checked(declared(formats)==[("f",("a.charFormat",)),("g",("d.charFormat",))],"same live formats")
    size_check=rest.pop(1)
    checked(early(size_check,False)==("&&",("!",("f.isImageFormat",)),
            ("!=",("authoredPointSize","f"),("authoredPointSize","g"))),"independent logical text size")
    split=rest.pop(3)
    def entry(it,position):
        return ("startsReading",it,position,("qMax","left","right"))
    checked(early(split,False)==("||",("!=",("f.hasProperty","Reading"),("g.hasProperty","Reading")),
        ("&&",("f.hasProperty","Reading"),("!=",entry("it","left"),entry("jt","right")))),
        "reading boundaries in the overlap, independent of local group numbers")
    loop=[fragments,formats,*rest]
    checked(early(loop[2],False)==("!=",("isFormula","f"),("isFormula","g")),"TeX type")
    checked(early(loop[3],False)==("&&",("&&",("!","pureMarkdown"),("!",("code","b"))),
            ("operator!=",("inlineCss","f","default"),("inlineCss","g","default"))),"authored CSS")
    text=lambda a,n:(a+".stringProperty",n)
    tex,math,photo=loop[4]["inner"]
    expect(tex,("isFormula","f"))
    mathFields=sides(early(unique(math["inner"]),False))
    checked(mathFields[:2]==[("operator!=",text("f","Source"),text("g","Source")),
            ("!=",("f.boolProperty","Display"),("g.boolProperty","Display"))],"TeX contents and mode")
    diff=lambda name:(("operator!=" if name in ("foreground","background") else "!="),
                      ("f."+name,),("g."+name,))
    checked(len(mathFields)==3 and mathFields[2][:2]==("&&",("!","pureMarkdown")) and
            sides(mathFields[2][2])==[("!=",("authoredPointSize","f"),("authoredPointSize","g")),
            diff("foreground"),diff("background"),diff("fontUnderline")],"authored math style")
    image=sides(expr(photo["inner"][0])[2])
    checked(image==[("operator!=",((("f.toImageFormat",),"name"),),((("g.toImageFormat",),"name"),)),
            ("operator!=",text("f","ImageAltText"),text("g","ImageAltText")),
            ("operator!=",text("f","ImageTitle"),text("g","ImageTitle")),
            ("!",("operator==",("read","f","default"),("read","g","default")))],"image identity")
    other=sides(early(loop[5],False))
    checked(other[:6]==[("operator!=",text("f","Reading"),text("g","Reading")),
            ("operator!=",text("f","Style"),text("g","Style")),
            ("!=",("f.isImageFormat",),("g.isImageFormat",)),("!=",("linked","f"),("linked","g")),
            ("operator!=",("f.anchorHref",),("g.anchorHref",)),("operator!=",("f.toolTip",),("g.toolTip",))],
            "ruby, kind, link visibility, target and title")
    checked(len(other)==7 and other[6][:2]==("&&",("&&",("!",("code","b")),("!",("f.isImageFormat",)))) and
            sides(other[6][2])==[("!=",(">=",("f.fontWeight",),"Bold"),(">=",("g.fontWeight",),"Bold")),
            *map(diff,("fontItalic","fontStrikeOut","fontUnderline","fontFixedPitch","foreground",
                       "background","verticalAlignment","fontOverline"))],"all authored text styles")
    ends,advance,next_=loop[6:]
    checked(declared(ends)==[("stop",("+","left","n")),("end",("+","right","m"))],"guarded ends")
    for node,l,h,it,at in [(advance,"stop","end","it","left"),(next_,"end","stop","jt","right")]:
        expect(node["inner"][0],("<=",l,h))
        checked(list(map(expr,node["inner"][1]["inner"]))==[("=",at,l),("operator++",it)],"advance covered side")
    returned(done,("&&",("&&",("&&",("it.atEnd",),("jt.atEnd",)),("==","left",("-","count","1"))),
                  ("==","right",("-","count","1"))))
    expect(m["emphasisPatch"][1]["inner"][0],("||",("!",("bodyLine","live")),("!",("literalParagraph","live","original"))))
    def calls(name,fn):
        return [expr(n) for op in m[name] for n in walk(op) if n.get("kind") in ("CXXMemberCallExpr","CallExpr")
                and any(x.get("name",x.get("referencedDecl",{}).get("name"))==fn
                        for x in walk(n["inner"][0]))]
    checked(set(calls("verifyDraftLine","sameBlockRole"))=={("sameBlockRole","live","b")},"draft role")
    checked(calls("planCell","sameParagraphRole")==[("sameParagraphRole","b","other")],"cell projection")
    checked(calls("writeParagraph","sameOwner")==[
        ("this.sameOwner","block","block",(doc+".begin",),(doc+".lastBlock",)) for doc in ("parsed","check")
        ],"literal and quoted code owner")
    return fields


def numbers(m):
    token=m["orderedToken"]
    expect(init(token[0],"list"),("b.textList",))
    expect(init(token[2],"f"),("list.format",))
    expect(init(token[3],"rank"),("rank","list","b"))
    expect(init(token[4],"number"),("+",("construct","qint64",("start","f")),"rank"))
    expect(token[5]["inner"][1],("=",("*","ordinal"),"number"))
    checked(early(token[6],("list.itemText","b"))==("||",("||",("!=",("f.style",),"ListDecimal"),
             ("<","rank","0")),("<","number","0")),"ordinary decimal domain")
    checked([json.loads(n["value"].removeprefix("u")) for n in walk(token[7]) if n.get("kind")=="StringLiteral"]==["."],
            "default decimal suffix")
    returned(token[8],("operator+",("operator+",("f.numberPrefix",),("digits",("construct","unsigned int","number"))),"suffix"))
    _,use,space,_=m["listPrefix"][5]["inner"][1]["inner"][-1]["inner"][0]["inner"]
    expect(use,("operator+=","marker",("orderedToken","b",("&","number"))))
    checked(any(n.get("referencedDecl",{}).get("name")=="orderedToken" for op in m["writeSibling"] for n in walk(op)),
            "same number emitter for Enter")
    cond,store=m["writeParagraph"][13]["inner"]
    gate=("&&",("block.textList",),("old.isEmpty",))
    for term in (("!","g.removed"),("==","g.before","start"),("==","g.start",("block.position",)),
                 ("==","g.length",("-",("block.length",),"1")),((("this.bodyOwners.item","end"),"operator bool"),)):
        gate=("&&",gate,term)
    expect(cond,gate)
    checked(expr(store["inner"][0])[2][:7]==("fields","g.before","0","g.length",arrow("owner","first"),arrow("owner","last"),
             ("writeOwner","block","block","this.page.pureMarkdown")),"reissue entire bound empty item")
    checked([json.loads(n["value"]) for n in walk(space) if n.get("kind")=="StringLiteral"]==["  "," "],
            "marker gap")
    expect(m["append"][7]["inner"][0],("countedBlank",("==","kind","Body"),"explicitEmpty",
            ("inlineText.isEmpty",),("==",("b.length",),"1")))
    expect(m["append"][11],("operator+=","this.result",("this.prefix","b","depth")))


def lower(m):
    cuts(m)
    publish(m)
    roles(m)
    numbers(m)
    return program


program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender StringEditor IndexedRows OwnerKernel OwnerPath CommandProgram
  RuleOwnerProgram ParagraphProgram ImageLabelProgram.
Require SemanticKernel.
(* A slot is the physical command's item in its pre-edit ownership map.
   A missing binding cannot acquire a position from the exported string. *)
Record Bound := bound { from:nat; past:nat }.
Fixpoint gather s last rows :=
 match (rows:list Bound) with
 | []=>Some last
 | h::t=>if andb (SemanticKernel.grant (from h) (past h) (length s) false)
    (andb (Nat.ltb last (from h)) (onlyLF (selected s last (from h-last)))) then gather s (past h) t else None end.
Definition bind s rows :=
 match rows with []=>None|h::t=>
 if SemanticKernel.grant (from h) (past h) (length s) false then
 option_map (bound (from h)) (gather s (past h) t) else None end.
Definition blankSite s at_ :=
 if SemanticKernel.grant at_ at_ (length (s:Text)) true then Some (bound at_ at_) else None.
Definition spelling (x:Bound) left right pre post raw :=
 if Nat.eqb (from x) (past x) then pre++raw++post
 else (if left:bool then [10] else [])++raw++(if right:bool then [10] else []).
Definition choose s x generated (old live:list OwnerPath.Block):=
 let prior:=selected s (from x) (past x-from x) in
 if andb (andb (Nat.ltb (from x) (past x)) (negb (equal prior generated))) (sameOwner live old)
 then prior else generated.
Definition publish limit s x data old live :=
 publishSlice limit s (Offset (from x)) (Offset (past x)) (choose s x data old live).
Definition ordinal size less same initial :=
 option_map (fun k=>initial+k) (ParagraphProgram.rank less same size).
Definition numberText n:=match n with
 | 0=>Some [48]|_=>printDigits 10 n [] end.
Definition marker prefix suffix n :=
 option_map (fun digits=>prefix++digits++(match (suffix:Text) with []=>[46]|_=>suffix end)++
    (if Nat.ltb n 10 then 32::[32] else [32])) (numberText n).
Definition item depth indentation prefix suffix n task heading content :=
 option_map (fun mark=>ParagraphProgram.quoted depth++indentation++mark++task++heading++content)
     (marker prefix suffix n).
"""

# Run ends are block-relative and monotonically increasing. Equal
# formatting is checked once per overlap, not by Qt fragment count.
program+="""
(* The code CSS and the variable-length anchor list are independent of
   the paragraph CSS. Empty and absent anchors remain distinct. *)
Record Decorations:=decorations {
 identifiers:list Text; explicitBlock:bool; literalCell:bool; codeStyle:Text
}.
Definition bareBlock:=decorations [] false false [].
Fixpoint labels (ids:list Text) rest:Text:=
 match ids with []=>0::rest | x::xs=>S (length x)::(x++labels xs rest) end.
Definition decorate d rest :=
 labels (identifiers d) (length (codeStyle d)::(codeStyle d++
 (if explicitBlock d then 1 else 0)::(if literalCell d then 1 else 0)::rest)).
Record Structure := structure {
 literal:bool; code:bool; rule:bool; priorCode:bool; priorList:bool; heading:nat; task:nat; hard:bool;
 quote:nat; indentation:nat; language:Text; paragraph:Text;
 cell:option (nat*nat*nat*nat); listing:option (nat*Text); decoration:Decorations
}.
Definition bit (b:bool):=if b then 1 else 0.
Definition listKey (m:option (nat*Text)) :Text:=
 match m with None=>[0]|Some (f,p)=>1::f::p end.
Definition cellKey (m:option (nat*nat*nat*nat)):Text:=
 match m with None=>[0]|Some (r,c,h,w)=>1::r::c::h::[w] end.
Definition tag s:=decorate (decoration s) (bit (literal s)::bit (code s)::bit (rule s)::bit (priorCode s)::bit (priorList s)::heading s::task s::bit (hard s)::
 quote s::indentation s::length (language s)::(language s++length (paragraph s)::
 (paragraph s++cellKey (cell s)++listKey (listing s)))).
Definition sameList l r:=match l,r with
 | None,None=>true |Some (a,p),Some (b,q)=>SemanticKernel.list (Nat.eqb a b) (equal p q)
 | _,_=>false end.
Record Run:=run { beginsAt:nat; endAt:nat; face:Text }.
Definition fits size cursor r:=
 SemanticKernel.fragment cursor (beginsAt r) (endAt r-beginsAt r) size.
Fixpoint compareCovered fuel size i j (left right:list Run):=
 match left,right with
 | [],[]=>andb (Nat.eqb i size) (Nat.eqb j size)
 | a::xs,b::ys=>match fuel with
   | 0=>false
   | S n=>if andb (andb (fits size i a) (fits size j b)) (equal (face a) (face b)) then
       let l:=Nat.leb (endAt a) (endAt b) in let r:=Nat.leb (endAt b) (endAt a) in
       compareCovered n size (if l then endAt a else i) (if r then endAt b else j)
                             (if l then xs else left) (if r then ys else right)
      else false end
 | _,_=>false end.

Fixpoint compareRuns fuel (left right:list Run):=
 match left,right with
 | [],[]=>true
 | a::xs,b::ys=>match fuel with
   | 0=>false
   | S n=>if equal (face a) (face b) then
       compareRuns n (if Nat.leb (endAt a) (endAt b) then xs else left)
                     (if Nat.leb (endAt b) (endAt a) then ys else right)
      else false end
 | _,_=>false end.
Fixpoint styleAt p rs:=match rs with
 | []=>None|r::t=>if Nat.ltb p (endAt r) then Some (face r) else styleAt p t end.
Definition equivalent a b r s left right :=
 agrees (equal a b) (equal (tag r) (tag s))
        (compareCovered (length left+length right) (length a) 0 0 left right).
"""

# Keep the reparsed slice separate from the pre-command Qt observation.
# A stale or mis-bound replay must not be assumed equal to that observation.
program+="""
Record ObservedRow:=row { data:Text; edge:nat; shape:Structure; runs:list Run }.
Definition nativeMatch a b :=
 equivalent (data a) (data b) (shape a) (shape b) (runs a) (runs b).
Fixpoint matchesRows (xs ys:list ObservedRow) :=
 match xs,ys with
 | x::l,y::r=>if nativeMatch x y then
     match l,r with [],[]=>true|_::_,_::_=>matchesRows l r|_,_=>false end
     else false
 | _,_=>false end.
Definition finishWire (prior generated:Text) (live:list ObservedRow)
                       (parse:Text->list ObservedRow) :=
 if andb (andb (Nat.ltb 0 (length prior)) (negb (equal prior generated)))
         (matchesRows live (parse prior)) then prior else generated.
Definition finish cap pre old post generated live parse :=
 publishSlice cap (pre++old++post) (Offset (length pre)) (Offset (length pre+length old))
   (finishWire old generated live parse).
"""
