"""Project paragraph heads, indentation columns and physical separators.
The marker is scanned on the completed stream at the two production sites.
QTextList membership, ordering of its items and imported labels are inputs."""
import json
if __package__:
    from .frames import methods,init,expect,early,returned,expr,strip,checked
    from .viewport import walk,unique,editor_declaration
else:
    from frames import methods,init,expect,early,returned,expr,strip,checked
    from viewport import walk,unique,editor_declaration


def extract_paragraph():
    m=methods('document/paragraphmarker.h','Markdown::ParagraphMarker',dict(extendedWidth=1,protect=2,escapedEnd=1))
    m.update(methods('document/markdownblocks.h','Markdown::BlockWriter',dict(explicitParagraph=3,begin=3,separator=5,prefix=2,listPrefix=3,append=2,finish=1,quoted=1)))
    for name in ('rank','prepare','restore','candidate'):
        m[name]=editor_declaration('../document/listmarkers.h','ListMarkers::'+name,'FunctionDecl',name,definition=True)['inner'][-1]['inner']
    m.update(methods('document/markdownwriter.cpp','Markdown::(anonymous namespace)::InlineWriter',dict(render=2)))
    m["transform"]=editor_declaration("../document/sourceformat.cpp","SourceFormat::(anonymous namespace)::transform","FunctionDecl","transform",definition=True)["inner"][-1]["inner"]
    return lower(m)


def lower(m):
    def unit(e):
        return ((e,"unicode"),)
    guard,first,i,start,branch,missing,done=m["extendedWidth"]
    checked(early(guard,"0")==("<",("line.size",),"3"),"minimum marker")
    expect(init(first,"first"),unit(("line.front",)))
    expect(init(i,"i"),("if",("opening","first"),"1","0"))
    expect(init(start,"start"),"i")
    alpha,step,number=branch["inner"]
    expect(alpha,("letter","first"))
    expect(step,("++","i"))
    expect(number["inner"][0],("&&",("&&",("<","i",("line.size",)),("<",("-","i","start"),"9")),
                               ("digit",unit(("line.at","i")))))
    expect(number["inner"][1],("++","i"))
    checked(early(missing,"0")==("||",(">=",("+","i","1"),("line.size",)),
           ("!",("pad",unit(("line.at",("+","i","1")))))),"marker consumes a pad")
    returned(done,("if",("extended","first",unit(("line.at","i")),("-","i","start")),("+","i","1"),"0"))
    stop,left,right=m["protect"]
    checked(early(stop,None)==("||",("text.isEmpty",),"cell"),"only paragraph text")
    for where,op,index in [("front",left,"0"),("back",right,("-",("text.size",),"1"))]:
        cond,assign=op["inner"]
        ch=unit(("text."+where,))
        rule=("protectEdge","cell",ch)
        expect(cond,("||",("extendedWidth","text"),rule) if where=="front" else rule)
        name,a,n,value=strip(assign)["inner"]
        checked([expr(x) for x in (name,a,n)]==["text.replace",index,"1"],"one UTF-16 unit")
        checked([json.loads(x["value"]) for x in walk(value) if x["kind"]=="StringLiteral"]==["&#",";"],"entity")
        expect(unique(x for x in walk(value) if x["kind"]=="CallExpr"),("digits",ch))
    expect(m["render"][-2],("protect","this.result","this.cell"))
    cond,body=m["render"][-3]["inner"]
    expect(cond,("&&","this.heading",("this.result.endsWith","35","default")))
    pos,scan,escape=body["inner"]
    expect(init(pos,"first"),("-",("this.result.size",),"1"))
    expect(scan["inner"][0],("&&","first",("operator==",("operator[]","this.result",("-","first","1")),"35")))
    expect(scan["inner"][1],("--","first"))
    expect(escape["inner"][0],("closingHashes","this.heading",("!","first"),("if","first",
        unit(("operator[]","this.result",("-","first","1"))),"0")))
    expect(escape["inner"][1],("this.result.insert","first","92"))
    end,loop,parity=m["escapedEnd"]
    expect(init(end,"i"),("line.size",))
    expect(loop["inner"][0],("&&","i",("operator==",("line.at",("-","i","1")),"92")))
    expect(loop["inner"][1],("--","i"))
    returned(parity,("!=",("%",("-",("line.size",),"i"),"2"),"0"))
    rank_guard,window,rank_loop,rank_result=m["rank"]
    checked(early(rank_guard,("-","1"))==("||",("||",("!","list"),("!",("block.isValid",))),("!=","list",("block.textList",))),"membership")
    checked([expr(x["inner"][-1]) for x in window["inner"]]==["0",("list.count",)],"rank window")
    expect(rank_loop["inner"][0],("<","first","end"))
    midpoint,hit=rank_loop["inner"][1]["inner"]
    expect(init(midpoint,"middle"),("+","first",("/",("-","end","first"),"2")))
    checked([expr(x) for x in hit["inner"]]==[("<",((("list.item","middle"),"position"),),("block.position",)),
               ("=","first",("+","middle","1")),("=","end","middle")],"partition by position")
    returned(rank_result,("if",("&&",("<","first",("list.count",)),("operator==",("list.item","first"),"block")),"first",("-","1")))
    empty,sep=m["separator"]
    checked(early(empty,((("construct","BlockBoundary",("fields","2","0")),"lineFeeds"),"empty"))=="empty","interior")
    returned(sep,("if",("structural","hardBreak",("==","before","Body"),("==","after","Body"),
                         ("==","before","Item"),("==","after","Item"),"sameQuote"),"1","2"))
    check,close,ifstart,clear,*reset=m["begin"]
    expect(close,("this.closeFence",))
    expect(ifstart["inner"][0],("==","this.previous","Start"))
    expect(unique(ifstart["inner"][1]["inner"]),("operator+=","this.result",("rect",("if",("==","kind","Table"),
           ("beforeFirstTable","this.blanks"),"this.blanks"),"10")))
    prior,extra,count,lf,pad=ifstart["inner"][2]["inner"]
    expect(init(extra,"empty"),("if",("&&",("==","this.previous","Table"),("==","kind","Table")),
          ("qMax","0",("-","this.blanks","1")),"this.blanks"))
    expect(init(count,"count"),("separator","this.previous","kind","this.hard",("==","depth","this.quote"),"empty"))
    expect(lf,("operator+=","this.result","10"))
    expect(pad["inner"][0],(">","count","1"))
    expect(pad["inner"][1],("operator+=","this.result",((("operator+",("quoted",("qMin","depth","this.quote")),"10"),
           "repeated"),("-","count","1"))))
    expect(clear["inner"][0],("!=","this.quote","depth"))
    expect(clear["inner"][1],("this.columns.clear",))
    checked([expr(n) for n in reset]==[("=","this.previous","kind"),("=","this.quote","depth"),
                                       ("=","this.blanks","0"),("=","this.hard","nextHard")],"begin state")
    prefix=m["prefix"]
    expect(init(prefix[0],"text"),("quoted","depth"))
    level,resize,parent,emit=prefix[1]["inner"][-1]["inner"]
    expect(resize,("this.columns.resize","level"))
    expect(init(parent,"parent"),("if",(">","level","1"),("this.columns.at",("-","level","2")),"0"))
    returned(emit,("operator+","text",("listPrefix","b",("&",("this.columns.last",)),"parent")))
    expect(prefix[3]["inner"][0],("&&",(">","level","0"),("<=","level",("this.columns.size",))))
    expect(prefix[3]["inner"][1]["inner"][1],("operator+=","text",("rect",("this.columns.last",),"32")))
    marker=m["listPrefix"]
    expect(init(marker[3],"tabs"),("qMax","0",("-",("f.indent",),"1")))
    expect(init(marker[6],"indent"),("qMax",("*","4","tabs"),"parent"))
    expect(marker[7]["inner"][1],("=",("*","column"),("+","indent",("construct","int",("marker.size",)))))
    returned(marker[-1],("operator+",("if",(">","indent",("*","4","tabs")),("rect","indent","32"),("rect","tabs","9")),"marker"))
    append=m["append"]
    expect(init(append[6],"explicitEmpty"),("explicitParagraph","b","format","kind"))
    returned(unique(m["explicitParagraph"]),("&&",("==",("b.length",),"1"),("||",("||",("format.boolProperty","LegacyEmpty"),
           ("==","kind","Continuation")),("==","kind","Quote"))))
    expect(append[7]["inner"][0],("&&",("&&",("&&",("==","kind","Body"),("!","explicitEmpty")),("inlineText.isEmpty",)),("==",("b.length",),"1")))
    expect(append[7]["inner"][1]["inner"][0],("++","this.blanks"))
    expect(append[10],("this.begin","kind","depth",("||","explicitEmpty",("format.boolProperty","HardBreak"))))
    expect(append[11],("operator+=","this.result",("this.prefix","b","depth")))
    expect(append[13]["inner"][1],("operator+=","this.result",("operator+",("rect","heading","35"),"32")))
    last,omit,owner,finish=m["finish"]
    expect(last,("this.closeFence",))
    checked(early(omit,None)==("!","includeSeparators"),"partial write")
    expect(init(owner,"owner"),("if",("&&","this.completedFence","this.blanks"),"Code","this.previous"))
    expect(finish,("operator+=","this.result",("rect",((("end","owner"),"lineFeeds"),"this.blanks"),"10")))
    sample=m["prepare"]
    cursor,tabs,spaces,emit=m["candidate"]
    expect(init(cursor,"at"),"0")
    expect(tabs["inner"][0],("&&",("<","at",("line.size",)),("operator==",("line.at","at"),"9")))
    expect(tabs["inner"][1],("++","at"))
    expect(spaces["inner"][0],("!","at"))
    expect(spaces["inner"][1]["inner"][0],("&&",("&&",("<","at","3"),("<","at",("line.size",))),
          ("operator==",("line.at","at"),"32")))
    expect(spaces["inner"][1]["inner"][1],("++","at"))
    returned(emit,("rect","at",("extendedWidth",("line.sliced","at"))))
    expect(sample[2]["inner"][-1]["inner"][0],(("candidate","line"),"second"))
    checked(early(sample[3],"styles")==("!","found"),"same scanner on quick path")
    gate,candidate,skip,end,extra,style,spelling,wire,replace,record=sample[6]["inner"][-1]["inner"]
    expect(gate["inner"][0],("!",("context.allowsMarkup","line")))
    expect(candidate["inner"][0]["inner"][0],("candidate","line"))
    expect(skip["inner"][0],("!","width"))
    expect(init(end,"end"),("+","at","width"))
    expect(extra["inner"][0],("&&",("<","end",("line.size",)),("pad",unit(("line.at","end")))))
    expect(extra["inner"][1],("++","end"))
    expect(init(style,"style"),("format",("line.mid","at","width"),"default"))
    expect(init(spelling,"spelling"),("line.mid","at",("-","end","at")))
    expect(replace,("line.replace","at",("-","end","at"),"replacement"))
    expect(record,("styles.append",("fields","style","spelling")))
    checked(any(n.get("kind")=="StringLiteral" and n["value"]=='"1. "' for n in walk(wire)),"parser list")
    expect(unique(n for n in walk(m["restore"][-1]) if n.get("kind")=="CXXMemberCallExpr" and
           any(c.get("name")=="insertText" for c in n["inner"])),("c.insertText","saved.marker"))
    mark=unique(n for n in walk(m["transform"][-3]) if
         n.get("kind")=="CallExpr" and any(x.get("referencedDecl",{}).get("name")=="syntheticBreak"
         for x in walk(n["inner"][0])))
    expect(mark["inner"][-1],("escapedEnd","line"))
    checked([n["value"] for n in walk(m["quoted"][0]) if n["kind"]=="StringLiteral"]==['u"> "'],"quote prefix")
    return program


program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender Metadata SourceLex ContainerProgram ImageLabelProgram ParagraphKernel RuleOwnerProgram.
Definition extendedWidth (line:Text) :=
 match line with
 | first::_::_::_=>
   let begin_:=if opening first then 1 else 0 in
   let count:=if letter first then 1 else decimalHead 9 (skipn begin_ line) in
   let i:=begin_+count in
   match skipn i line with
   | stop::space::_=>if andb (pad space) (extended first stop count) then S i else 0
   | _=>0 end
 | _=>0 end.
Definition candidate (s:Text) :=
 let n:=whitespace true s in
 extendedWidth (skipn (if Nat.eqb n 0 then countSpaces 3 s else n) s).
Definition ready (ss:list Text) :=any (fun s=>negb (Nat.eqb (candidate s) 0)) ss.
Definition edgeEntity c := match printDigits 5 c [] with
 | Some ds=>38::35::ds++[59] | None=>[] end.
Definition protectHead s:=
 match s with []=>[] | c::t=> if orb (negb (Nat.eqb (extendedWidth s) 0)) (protectEdge false c)
    then edgeEntity c++t else s end.
Definition protectTail s:=
 match reverseText s with []=>[] | c::t=>if protectEdge false c
    then reverseText t++edgeEntity c else s end.
Definition protect cell s:= if cell:bool then s else protectTail (protectHead s).
Definition escapedEnd s:=Nat.odd (equalRun 92 (reverseText s)).
Definition rank (less same:nat->bool) size:=
 match partition less (S size) 0 size with
 | Some i=> if andb (Nat.ltb i size) (same i) then Some i else None
 | None=>None end.
Fixpoint quoted depth : Text:=match depth with 0=>[] | S d=>62::32::quoted d end.
Fixpoint repeatChar c n : Text:=match n with 0=>[] | S d=>c::repeatChar c d end.
Definition indent tabs parent := Nat.max (4*tabs) parent.
Definition prefix tabs parent :=
 let w:=indent tabs parent in if Nat.ltb (4*tabs) w then repeatChar 32 w else repeatChar 9 tabs.
Definition columnOf tabs parent (marker:Text):=indent tabs parent+length marker.
Definition continuation depth width payload := quoted depth++repeatChar 32 width++payload.
Definition heading n payload:=repeatChar 35 n++32::payload.
Definition ordinary k:=match k with KBody=>true|_=>false end.
Definition item k:=match k with KItem=>true|_=>false end.
Definition separator l r hard sameQuote empty :=
 if Nat.eqb empty 0 then if structural hard (ordinary l) (ordinary r) (item l) (item r) sameQuote then 1 else 2
 else 2+empty.
Fixpoint padding q n:Text:=match n with 0=>[] | S m=>quoted q++10::padding q m end.
Definition between l r hard q d empty:=10::padding (Nat.min q d)
 (separator l r hard (Nat.eqb q d) empty-1).
Definition finish k (closed:bool) blanks :=
 lineFeeds (if andb closed (negb (Nat.eqb blanks 0)) then KCode else k) blanks.
"""
