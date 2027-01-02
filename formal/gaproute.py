"""Lower recovery branches after the source grant is fixed.

The lexical map, observations of cells and Qt blocks, and generation
of the proposals remain separate inputs. No proposal supplies its own
left or right source grant.
"""
import json
if __package__:
    from .frames import checked, expect, expr, early, returned, init, strip, unique, methods, arrow
    from .viewport import walk, editor_declaration
else:
    from frames import checked, expect, expr, early, returned, init, strip, unique, methods, arrow
    from viewport import walk, editor_declaration


def refs(node):
    return [n["referencedDecl"]["name"] for n in walk(node) if n.get("kind")=="DeclRefExpr"]


def declarations(stmt):
    return [(v["name"],expr(v["inner"][-1])) for v in stmt["inner"]]


def assignment(node,test,update):
    checked(node["kind"] in ("WhileStmt","IfStmt") and list(map(expr,node["inner"]))==[test,update],
            ("guarded update",test,update))


def source_bounds(g):
    expect(init(g[0],"grant"),"input.grant")
    expect(init(g[2],"source"),("construct","QStringView","this.markdown"))
    expect(init(g[3],"original"),("source.sliced","grant.first",("-","grant.last","grant.first")))
    returned(unique(init(g[4],"splice")["inner"][-1]["inner"]),
             ((("original.toString",),"replace"),("-","first","grant.first"),("-","last","first"),"value"))
    expect(init(g[5],"base"),"this.bodyBaseline.visible")
    expect(init(g[6],"doc"),("this.page.document",))
    checked(declarations(g[7])==[("first",("doc.findBlock","after")),
            ("last",("doc.findBlock",("+","after","added")))],"first and last live blocks")
    expect(init(g[8],"cell"),((("construct","QTextCursor","first"),"currentTable"),))
    expect(init(g[9],"current"),("if","cell",("cell.cellAt","after"),("rect",)))
    expect(init(g[10],"singleCell"),("&&",("&&",("current.isValid",),
        ("inside","after",("+","after","added"),("current.firstPosition",),("current.lastPosition",))),
        ("!",("this.ownsGrid",("*","cell"),"after",("+","after","added")))))
    condition,cell=g[11]["inner"]
    expect(condition,"singleCell")
    loop=unique(cell["inner"])
    expect(loop["inner"][1]["inner"][0]["inner"][-1],"owners")
    guard,send=loop["inner"][-1]["inner"]
    expect(guard["inner"][0],("||",("||",("||",("!=","owner.table","cell"),
        ("!=",("current.row",),"owner.row")),("!=",("current.column",),"owner.column")),
        ("!",("grant.permits","owner.first",("-","owner.last","owner.first")))))
    checked(guard["inner"][1]["kind"]=="ContinueStmt","skip unrelated or partial cells")
    returned(send,("operator()","splice","owner.first","owner.last",
         ("serializeCellMarkdown","cell","owner.row","owner.column","this.page.pureMarkdown","Entity")))
    returned(unique(init(g[12],"previous")["inner"][-1]["inner"]),
             ("if","at",("+",("construct","int",("source.lastIndexOf","10",("-","at","1"),"default")),"1"),"0"))
    lf,stop=init(g[13],"next")["inner"][-1]["inner"]
    expect(init(lf,"lf"),("construct","int",("source.indexOf","10","at","default")))
    returned(stop,("if",("<","lf","0"),("construct","int",("source.size",)),"lf"))
    checked(declarations(g[14])==[("a",("construct","int","grant.first")),
            ("z",("construct","int","grant.last"))],"inclusive and exclusive anchors")
    for node,name,key,op,fn,at in (
        (g[15],"a","input.first","qMax","previous","input.first"),
        (g[16],"z","input.last","qMin","next",("+","input.last","1"))):
        assignment(node,("&&",("&&","removed",(">=",key,"a")),("<",key,"z")),
                   ("=",name,(op,name,("operator()",fn,at))))
    for loop,op,x,y,at,anchor,step in (
        (g[17],"<","a","z","a","input.first","++"),
        (g[18],">","z","a",("-","z","1"),"input.last","--")):
        checked(loop["kind"]=="WhileStmt","keep hidden line breaks")
        assignment(loop,("&&",("&&",(op,x,y),("operator==",("operator[]","source",at),"10")),
                  ("!=",at,anchor)),(step,x))
    expect(init(g[19],"left"),("qBound","a",("if",("<","input.first","0"),"a","input.first"),"z"))
    expect(init(g[20],"right"),("if","removed",("qBound","left",
           ("if",("<","input.last","0"),"z",("+","input.last","1")),"z"),"left"))
    guard,part=g[21]["inner"]
    expect(guard,"singleCell")
    val,protect,send=part["inner"]
    expect(init(val,"value"),("serializeCellSlice","cell","current","after",("+","after","added"),
                                "this.page.pureMarkdown","Entity"))
    assignment(protect,("!",("verbatim","first")),("operator=","value",
          ("isolateCellMarkup","source","left","right",("move","value"))))
    returned(send,("operator()","splice","left","right","value"))
    expect(init(g[22],"payload"),("text.mid","after","added"))
    loop=g[-2]["inner"][-1]["inner"][0]["inner"][-1]["inner"]
    value,context,replace,_,_,parse,visible,accept=loop
    expect(init(value,"value"),("proposal.mid",("-","a","grant.first"),
         ("-",("-",("proposal.size",),("-","a","grant.first")),("-","grant.last","z"))))
    expect(init(context,"context"),("this.markdown.mid","lo",("-","hi","lo")))
    expect(replace,("context.replace",("-","a","lo"),("-","z","a"),"value"))
    expect(parse,("this.importBody",("&","parsed"),("this.bodyOwners.contextual","context"),
            ("defaultValue","const QString"),"Metadata","default","default","default"))
    expect(init(visible,"visible"),("bodySpelling",("&","parsed")))
    checked(early(accept,"proposal")==("&&",("&&",("operator==","visible","isolated"),
            ("operator==","visible","live")),("this.sameOwner","first","last",
            ("parsed.begin",),("parsed.lastBlock",))),"same window text and metadata")


def endpoints(route):
    pure,left,right,head,single,cuts,ends,prefix,first,last,send=route
    expect(init(pure,"pure"),"this.page.pureMarkdown")
    expect(init(left,"ownsPrefix"),("&&",("==","start",("first.position",)),
            ("||",("==","left","0"),("operator==",("this.markdown.at",("-","left","1")),"10"))))
    expect(init(right,"ownsSuffix"),("&&",("==","stop",("-",("+",("last.position",),("last.length",)),"1")),
            ("||",("==","right",("this.markdown.size",)),("operator==",("this.markdown.at","right"),"10"))))
    frame=lambda b:((("construct","QTextCursor",b),"currentTable"),)
    expect(init(head,"head"),frame("first"))
    expect(single["inner"][0],("&&",("operator==","first","last"),("!","head")))
    owner,old,literal,inline=single["inner"][1]["inner"]
    checked(early(owner,("writeOwner","first","first","pure"))==
        ("&&",("&&",("&&","ownsPrefix","ownsSuffix"),("!",("verbatim","first"))),("!",("bodyLine","first"))),
        "entire source paragraph")
    expect(init(old,"old"),("this.bodyOwners.sourceLineAt","left"))
    incomplete=("!",((("completeCode","first","start","stop"),"isValid"),))
    checked(early(literal,((("first.text",),"mid"),("-","start",("first.position",)),("-","stop","start")))==
            ("&&",("verbatim","first"),("||",("||",("sourceLine","first"),
             ("&&",("old.operator bool",),(("operator->","old"),"fence"))),incomplete)),"literal edge")
    def isolated(what):
        return ("isolateCellMarkup","this.markdown","left","right",what)
    checked(early(inline,isolated(("writeInlineSlice","first","start","stop","pure")))==
            ("!",("code","first")),"single inline slice outside frames")
    expect(init(cuts,"cuts"),("defaultValue","Markdown::CutSequence"))
    checked(declarations(ends)==[("begin","first"),("end","last")],"ordered endpoint range")
    gate,grid,other=first["inner"]
    expect(gate,"head")
    expect(last["inner"][0],("begin.isValid",))
    tail,branch=last["inner"][1]["inner"]
    init_tail,selected,end_grid,end_other=branch["inner"]
    expect(init(init_tail,"tail"),frame("last"))
    expect(selected,"tail")
    for name,action,edge,block,extra in (("head","consumeHead","last",grid,()),("tail","consumeTail","first",end_grid,("default",))):
        guard,cut=unique(block["inner"])["inner"]
        expect(guard,("!",("this.ownsGrid",("*",name),"start","stop")))
        expect(cut,("operator()",action,(((name+"."+edge+"CursorPosition",),"block"),),
                    ("gridInterval",name,"start","stop","pure"),*extra))
    expect(other["inner"][0],("code","first"))
    expect(end_other["inner"][0],("code","last"))
    returned(send,isolated(("writeInterval","begin","end","pure","cuts")))


def blocks(route):
    endpoints(route)
    def source(name):
        return editor_declaration("../document/markdownwriter.cpp","Markdown::"+name,
            "FunctionDecl",name,definition=True)["inner"][-1]["inner"]
    returned(unique(source("writeInterval")),("writeSequence","first","last","pure",False,False,False,False,("&","cuts")))
    _,_,before,_,loop,after,_,output=source("writeSequence")
    expect(before["inner"][0],"cuts")
    expect(before["inner"][1],("writer.appendEdge","cuts.before"))
    start,_,gate,step,body=loop["inner"]
    expect(init(start,"b"),"first")
    expect(gate,("&&",("b.isValid",),("<=",("b.position",),("last.position",))))
    expect(step,("operator=","b",("b.next",)))
    table,found,whole,row=unique(body["inner"])["inner"]
    expect(init(table,"table"),((("construct","QTextCursor","b"),"currentTable"),))
    expect(found,"table")
    checked(list(map(expr,whole["inner"]))==[("grids.append","table"),
        ("writer.appendTable",("writeGridOwner","table","pure")),
        ("operator=","b",((("table.lastCursorPosition",),"block"),))],"consume complete frame once")
    expect(unique(row["inner"]),("writer.append","b",((("rect","b","pure","inCell"),"render"),"b","default")))
    expect(after["inner"][0],"cuts")
    checked(list(map(expr,after["inner"][1]["inner"]))==[("writer.appendEdge","cuts.after"),
        ("writer.finishInterval",)],"trailing endpoint follows all complete owners")
    returned(output,"writer.result")


def lower(m):
    doc,sync,install=m["bindBodyOwners"]
    expect(init(doc,"doc"),("this.page.document",))
    expect(sync["inner"][0],("!",("this.blockSummary.current","doc")))
    expect(sync["inner"][1],("this.blockSummary.reset","doc","default"))
    expect(install,("this.bodyOwners.bind","basis","doc","this.blockSummary","this.bodyBaseline.visible.text","retained"))
    source_bounds(m["bodyGapSpelling"])
    blocks(m["liveGapSource"])
    outside,whole,edge,free=m["ownsGrid"]
    expect(outside["inner"][0],("||",(">","start",("grid.firstPosition",)),("<","stop",("grid.lastPosition",))))
    returned(outside["inner"][1],False)
    expect(whole["inner"][0],("&&",("<","start",("grid.firstPosition",)),(">","stop",("grid.lastPosition",))))
    returned(whole["inner"][1],True)
    expect(init(edge,"edge"),("this.bodyBaseline.visible.original",("-",("grid.firstPosition",),"1")))
    returned(free,("||",("<","edge","0"),("!",((("this.bodyOwners.frame","edge","grid"),"operator bool"),))))
    _,touches,left,right,end=m["isolateCellMarkup"]
    guard=strip(unique(init(touches,"touches")["inner"][-1]["inner"])["inner"][0])
    expect(guard["inner"][0],("operator==","a","b"))
    op,ch,default=strip(guard["inner"][1])["inner"]
    checked(op["name"]=="contains" and expr(ch)=="a" and expr(default)=="default","touching delimiters")
    literal=unique(x["value"] for x in walk(op) if x.get("kind")=="StringLiteral")
    alphabet=json.loads(literal.removeprefix("u"))
    expect(left["inner"][0],("&&",(">","left","0"),("operator()","touches",
            ("source.at",("-","left","1")),("markup.front",))))
    expect(right["inner"][0],("&&",("<","right",("source.size",)),("operator()","touches",
            ("markup.back",),("source.at","right"))))
    for node,method in ((left,"prepend"),(right,"append")):
        fn,wire=strip(node["inner"][1])["inner"]
        expect(fn,"markup."+method)
        checked(strip(wire)["value"]=='"<!---->"',"same zero-ink separator")
    returned(end,"markup")
    local,spaces,bind,publish=m["publishOwnedBody"]
    expect(init(local,"map"),"basis")
    expect(init(spaces,"spaces"),("defaultValue","FrameSpaces"))
    expect(bind,("this.bindFrameSpaces","text","map","spaces"))
    call=strip(publish["inner"][0])["inner"]
    checked(list(map(expr,call[:-1]))==["publishGaps",("rect",),"this.committed",
            "this.bodyBaseline.visible",("text.size",),("&","map"),"rich"],"same visible basis")
    returned(unique(strip(call[-1])["inner"][-1]["inner"]),("this.finishGap","input","map","text","owners","spaces"))
    at,owner,chosen,fallback,skip,prior,put,result=m["finishGap"]
    expect(init(owner,"owner"),("map.ownerAt","at",("+","at","input.change.removed")))
    record=("operator->","owner")
    expect(chosen["inner"][0],("&&",("&&",("owner.operator bool",),
        ("==",(record,"first"),"input.grant.first")),("==",(record,"second"),"input.grant.last")))
    limits,blocks_,occurrence,spacing,output=chosen["inner"][1]["inner"]
    lookup=init(occurrence,"gap")
    checked(refs(lookup)==["spaces","at","at","input"],"same frame interval")
    checked(early(spacing,("this.frameSpacing",("gap.value",),(record,"first"),(record,"second")))==
        ("&&",("operator!=","gap",("spaces.cend",)),("||",("==","start","stop"),
            ("==",("first.length",),"1"))),"empty paragraph only")
    identity,merge,count=m["frameSpacing"]
    checked(early(identity,("this.markdown.mid","first",("-","last","first")))==
        ("==","space.prior","space.current"),"untouched separator")
    expect(merge["inner"][0],("!","space.current"))
    checked(refs(merge["inner"][1]).count("tableContinuation")==1 and
            [node["value"] for node in walk(merge) if node.get("kind")=="StringLiteral"]==['u"\\n\\n"'],
            "join to next paragraph")
    returned(count,("rect",("if",("==","space.current","1"),"2",
             ("+",("construct","qsizetype","space.current"),"2")),"10"))
    snapshot,confirm,offsets,plan,each,final=m["bindFrameSpaces"]
    expect(init(snapshot,"base"),"this.bodyBaseline.visible")
    checked(early(confirm,None)==("||",("||",("||",("!",("this.bodyBasis.operator bool",)),
                 ("!",("sameSnapshot",(arrow("this.bodyBasis","text"),),"this.markdown"))),
                 ("!=",("base.runs.covered",),("text.size",))),("operator!=","map.plain","base.text")),
            "one live and original extent")
    steps=init(plan,"bind")["inner"][-1]["inner"]
    for loop,start_,stop_,src in [(steps[1],"x","end","base.text"),(steps[2],"y","next","text")]:
        first_,_,limit,inc,check=loop["inner"]
        expect(init(first_,"n"),start_)
        expect(limit,("<","n",stop_))
        expect(inc,("++","n"))
        checked(early(check,None)==("operator!=",(src+".at","n"),"10"),"separator-only edit")
    expect(init(steps[17],"at"),("this.bodyOwners.frameEnd",
           ("base.original",("-",("frame.firstPosition",),"1")),("*","frame")))
    expect(init(steps[19],"past"),"at")
    expect(init(steps[21],"marker"),"tableContinuation")
    expect(init(steps[22],"feeds"),("-","past","at"))
    checked(early(steps[25],None)==("||",("==","past",("this.markdown.size",)),
           ("!=",("-","oldStop","original"),("if","joined","0",("qMax","1",("-","feeds","2"))))),
           "visible run fits source")
    expect(steps[26],("map.bindOwner","x","end","at","past",("this.markdown.size",)))
    checked(refs(steps[27])==["spaces","x","end","oldStop","original","b","start"],"observed extents")
    expect(final,("operator()","bind",("construct","int",("base.text.size",)),
                   ("construct","int",("text.size",))))
    checked(declarations(limits)==[("start","input.change.after"),("stop",("+","start","input.change.added"))],
            "full live receipt")
    checked(declarations(blocks_)==[(k,((("this.page.document",),"findBlock"),v))
            for k,v in (("first","start"),("last","stop"))],"same document for both endpoints")
    expect(output["inner"][0],("completeRange","first","last","start","stop"))
    returned(output["inner"][1],("writeOwner","first","last","this.page.pureMarkdown"))
    expect(init(fallback,"value"),("this.bodyGapSpelling","input","text","owners"))
    invalid,full,l,r,ordinary,grid=m["completeRange"]
    checked(early(invalid,False)==("||",("!",("first.isValid",)),("!",("last.isValid",))),"two live endpoints")
    for n,name,where in [(l,"left","first"),(r,"right","last")]:
        expect(init(n,name),((("construct","QTextCursor",where),"currentTable"),))
    checked(early(ordinary,True)==("&&",("!","left"),("!","right")),"both endpoints outside frames")
    returned(grid,("&&",("==","left","right"),
        ("whole","start","stop",("left.firstPosition",),("left.lastPosition",),False,False)))
    checked(early(full,False)==("!",("whole","start","stop",("first.position",),
        ("-",("+",("last.position",),("last.length",)),"1"),
        ("sameCodeBlock",("first.previous",),"first"),("sameCodeBlock","last",("last.next",)))),
        "shared block extent including table endpoints")
    expect(init(at,"at"),"input.change.before")
    checked(early(skip,"value")==("||",("||",("||",("<=","at","0"),("!=","input.grant.first",
        ("this.markdown.size",))),("value.isEmpty",)),("value.startsWith","10","default")),
        "preserve an existing line terminator")
    expect(init(prior,"prior"),("this.bodyOwners.lineAt",("-","at","1")))
    edge=("operator->","prior")
    expect(put["inner"][0],("&&",("&&",("&&",("&&",("prior.operator bool",),(edge,"finalRow")),
        ("==",((edge,"body"),"last"),("-","at","1"))),
        ("==",((edge,"enclosure"),"last"),("this.markdown.size",))),
        ("operator==",("this.bodyBaseline.visible.text.at",("-","at","1")),"10")))
    expect(put["inner"][1],("value.prepend",("rect",(("end","Code"),"separators"),"10")))
    returned(result,"value")
    declaration=editor_declaration("../document/sourceformat.h","SourceFormat::tableContinuation",
                                   "VarDecl","tableContinuation")
    marker=json.loads(unique(n["value"] for n in walk(declaration)
                             if n.get("kind")=="StringLiteral").removeprefix("u"))
    return PROGRAM.replace("@continuation@", "::".join(map(str,map(ord,marker)))+"::[]").replace("@alphabet@", "::".join(map(str,map(ord,alphabet)))+"::[]")


def extract_gap_route():
    writer=editor_declaration("../document/markdownwriter.cpp","Markdown::writeGridOwner",
      "FunctionDecl","writeGridOwner",definition=True)
    statement=unique(writer["inner"][-1]["inner"])
    checked(statement["kind"]=="ReturnStmt","direct grid encoder")
    fn,table,render=strip(unique(statement["inner"]))["inner"]
    expect(fn,"writeTable")
    expect(table,"table")
    checked(render["kind"]=="LambdaExpr","encode cell contents")
    expect(render["inner"][-2],"pure")
    returned(unique(render["inner"][-1]["inner"]),((("rect","block","pure",True),"render"),"block","column"))
    return lower(methods("editor/editor.h","Editor",dict(bodyGapSpelling=3,liveGapSource=6,ownsGrid=3,
                         isolateCellMarkup=4,publishOwnedBody=4,finishGap=5,frameSpacing=3,bindFrameSpaces=3,completeRange=4,bindBodyOwners=2)))


PROGRAM = """From Corelib Require Import Lists.ListDef.
Require Import EditRender Native Kernel MiddleProgram CellSpellingProgram.
Require OwnerSpan FragmentState ReceiptProgram ColumnKernel RuleOwnerProgram ParagraphProgram TableWire TableDocument GapBinding OwnerPath ScopeProgram RecoveryPath StructuralProgram SemanticProgram CodeStream.

Definition collision a b:=andb (Nat.eqb a b)
 (fold_right (fun c hit=>orb (Nat.eqb a c) hit) false (@alphabet@)).
Definition spacer (b:bool):=if b then CodeStream.separator else [].
Definition head x:=get x 0.
Definition last x:=get x (length x-1).
Definition isolate source a z spans markup :=
 match markup with
 | []=>RecoveryPath.emptyWrite false a z (firstn a source) (skipn z source) a z spans spans
 | _::_=>spacer (andb (Nat.ltb 0 a) (collision (get source (a-1)) (head markup)))++
           markup++spacer (andb (Nat.ltb z (length source)) (collision (last markup) (get source z)))
 end.

Definition atIndex at_ i:=match at_ with None=>false | Some n=>Nat.eqb i n end.
Definition includes a z index :=
 match index with None=>false |Some i=>andb (Nat.leb a i) (Nat.ltb i z) end.
Definition previous source i:=scan (fun k=>andb (Nat.ltb 0 k)
       (negb (Nat.eqb (get source (k-1)) LF))) Nat.pred i i.
Definition following source i:=scan (fun k=>andb (Nat.ltb k (length source))
       (negb (Nat.eqb (get source k) LF))) S (length source) i.
Definition lowEdge source start stop x removed :=
 if andb removed (includes start stop x) then
   Nat.max start (previous source (GapBinding.startOf x)) else start.
Definition highEdge source a stop y removed :=
 if andb removed (includes a stop y) then
   Nat.min stop (following source (GapBinding.afterOf y)) else stop.
Definition indentation source z x i:=
 andb (andb (Nat.ltb i z) (Nat.eqb (get source i) LF)) (negb (atIndex x i)).
Definition ending source a y i:=
 andb (andb (Nat.ltb a i) (Nat.eqb (get source (i-1)) LF)) (negb (atIndex y (i-1))).
Definition zone source start stop x y removed :=
 let a:=lowEdge source start stop x removed in
 let z:=highEdge source a stop y removed in
 let l:=scan (indentation source z x) S (z-a) a in
 let r:=scan (ending source l y) Nat.pred (z-l) z in (l,r).

Record CellId:=cellId { table:nat; row:nat; column:nat }.
Definition sameCell x y:=andb (andb (Nat.eqb (table x) (table y))
                                  (Nat.eqb (row x) (row y))) (Nat.eqb (column x) (column y)).
Record Address:=address { key:CellId; rawFirst:nat; rawPast:nat }.
Definition available a z c b :=
 andb (sameCell (key b) c) (andb (Nat.leb (rawFirst b) (rawPast b))
                        (permits a z (rawFirst b) (rawPast b-rawFirst b))).
Fixpoint locate a z c owners :=
 match owners with []=>None|b::t=>if available a z c b then Some b else locate a z c t end.
Record Cell:=cell { name:CellId; valid:bool; beginCell:nat; endCell:nat }.
Record Grid:=grid { firstPos:nat; lastPos:nat; field:Cell; matrix:TableDocument.Grid; retainedFrame:bool; intervalRows:list (nat*list (option Cell)) }.
(* The state before begin() belongs to this local observation.
   The old projection unconditionally inserted one LF between owners. *)
Record Seam:=seam {
 previousKind:RuleOwnerProgram.Kind; nextKind:RuleOwnerProgram.Kind;
 hardBefore:bool; quoteBefore:nat; quoteAfter:nat; blankCount:nat
}.
Definition breakBytes e :=
 let prior:=previousKind e in let next:=nextKind e in let n:=blankCount e in
 let pad:=match prior,next with
   | RuleOwnerProgram.KTable,RuleOwnerProgram.KTable=>n-1 | _,_=>n end in
 let extra:=match prior,next,n with
   | RuleOwnerProgram.KTable,RuleOwnerProgram.KTable,_=>[]
   | RuleOwnerProgram.KTable,_,0=>LF::@continuation@
   | _,_,_=>[] end in
 extra++ParagraphProgram.between prior next (hardBefore e) (quoteBefore e) (quoteAfter e) pad.
Record Row:=line { pos:nat; units:Text; fragments:list Fragment; frame:option Grid; codePast:option nat; opaque:bool; ordinaryRow:bool; interOwnerSeam:Seam }.
(* One observation per iteration, after skipping a fully consumed table.
   Each renderer receives exactly its typed input, never a source grant. *)
Record Writers:=writers {
 wholeCell:CellId->Text; sliceCell:CellId->nat->nat->Text;
 writeOwner:nat->nat->Text; inline:list Atom->Text
}.
Definition ownsGrid g start stop:=
 orb (andb (Nat.ltb start (firstPos g)) (Nat.ltb (lastPos g) stop))
     (andb (negb (retainedFrame g)) (andb (Nat.leb start (firstPos g)) (Nat.leb (lastPos g) stop))).
Fixpoint clippedCells w a z (xs:list (option Cell)):Text:=
 match xs with
 | []=>[]
 | x::t=>(match x with None=>[] | Some c=>sliceCell w (name c)
              (Nat.max a (beginCell c)) (Nat.min z (endCell c)) end)++
          match t with []=>[]|_=>(32::124::32::[])++clippedCells w a z t end end.
Fixpoint clippedRows w a z rule (xs:list (nat*list (option Cell))) :=
 match xs with []=>[] | (_,fields)::t=>clippedCells w a z fields++
    match t with []=>[]|(r,_)::_=>(32::124::LF::[])++(if Nat.eqb r 1 then rule++[LF] else [])++
                    (124::32::[])++clippedRows w a z rule t end end.
Definition projectedInterval g w start stop :=
 let spec:=map (fun c=>let '(_,l,r):=c in (2,l,r)) (TableDocument.specs (matrix g)) in
 (if Nat.ltb start (firstPos g) then (124::32::[]) else [])++
 clippedRows w (Nat.max start (firstPos g)) (Nat.min stop (lastPos g))
   (TableWire.divider spec) (intervalRows g)++
 (if Nat.ltb (lastPos g) stop then (32::124::[]) else []).
Definition deliver w start stop first last_ b :=
 let a:=Nat.max start (pos b) in let z:=Nat.min stop (pos b+length (units b)) in
 match frame b with
 | Some g=>if ownsGrid g start stop
      then TableDocument.encode (matrix g)
      else projectedInterval g w start stop
 | None=>match codePast b with
   | Some lastBlock=>writeOwner w (pos b) lastBlock
   | None=>if andb (andb (negb (Nat.eqb (pos b) first)) (negb (opaque b)))
              (orb (negb (Nat.eqb (pos b) last_)) (andb (negb (ordinaryRow b))
                          (Nat.eqb z (pos b+length (units b)))))
         then writeOwner w (pos b) (pos b)
         else if Nat.ltb a z then inline w (emitRange a z (pos b) (fragments b)) else [] end
 end.
Definition perRow w start stop first last_ b:=
 (if Nat.eqb (pos b) first then [] else breakBytes (interOwnerSeam b))++deliver w start stop first last_ b.
Record Body:=body {
 atStart:nat; atStop:nat; erased:bool; firstRaw:option nat; lastRaw:option nat;
 startRow:Row; endPos:nat; verbatim:bool; sourceOrBound:bool; visits:list Row;
 firstField:option Cell; spans:RecoveryPath.CodeEdges; owners:list Address; virtualExit:bool; slot:option (nat*nat); currentRows:FragmentState.Blocks;
 frameSpaces:option (nat*nat); endFrame:option Grid; firstBlock:ReceiptProgram.BlockView; lastBlock:ReceiptProgram.BlockView
}.
Definition terminal (old source:Text) rows i:=
 match i with
 | 0=>false
 | S j=>match ReceiptProgram.readLine rows j with
   | Some prior=>andb (andb (andb (ReceiptProgram.finalRow prior)
         (Nat.eqb (ReceiptProgram.bodyEnd prior) j))
         (Nat.eqb (snd (ReceiptProgram.enclosure prior)) (length source))) (Nat.eqb (get old j) LF)
   | None=>false end end.
Definition leading source point b (value:Text):Text:=
 match value with
 | []=>[]
 | ch::_=>if andb (andb (Nat.eqb point (length (source:Text))) (negb (Nat.eqb ch LF))) (virtualExit b)
    then BreakProgram.breaks (fst (RuleOwnerProgram.endOf RuleOwnerProgram.KCode)) else [] end.
Definition finish source point b (value:Text) := leading source point b value++value.
Definition firstLocation b:=OwnerSpan.locate 0 (atStart b) (currentRows b).
Definition lastLocation b:=OwnerSpan.locate 0 (atStop b) (currentRows b).
Definition fullWrite w b:=
 match firstLocation b,lastLocation b with
 | Some (l,_),Some (r,_)=>writeOwner w l r
 | _,_=>[] end.
Definition completeRange b:=
 match firstLocation b,lastLocation b with
 | Some (lo,_),Some (_,hi)=>
   let first_:=firstBlock b in let last_:=lastBlock b in
   andb (ColumnKernel.whole (atStart b) (atStop b) lo hi
          (andb (ReceiptProgram.inCode first_) (Nat.ltb (fst (ReceiptProgram.codeLimits first_)) lo))
          (andb (ReceiptProgram.inCode last_) (Nat.ltb hi (snd (ReceiptProgram.codeLimits last_)))))
   (match frame (startRow b),endFrame b with
   | None,None=>true
   | Some l,Some r=>andb (Nat.eqb (table (name (field l))) (table (name (field r))))
     (ColumnKernel.whole (atStart b) (atStop b) (firstPos l) (lastPos l) false false)
   | _,_=>false end)
 | _,_=>false end.
Definition entire a z b :=
 match slot b with
 | None=>false
 | Some (l,r)=>andb (andb (Nat.eqb l a) (Nat.eqb r z)) (completeRange b) end.
Definition ownsRow source l r b :=
 let first:=startRow b in
 andb (negb (ordinaryRow first))
 (andb (negb (verbatim b))
 (andb (Nat.eqb (pos first) (endPos b))
 (andb (Nat.eqb (atStart b) (pos first))
 (andb (Nat.eqb (atStop b) (pos first+length (units first)))
 (andb (match frame first with None=>true|_=>false end)
 (andb (orb (Nat.eqb l 0) (Nat.eqb (get source (l-1)) LF))
       (orb (Nat.eqb r (length source)) (Nat.eqb (get source r) LF)))))))).
Definition liveGap source l r w b :=
 let a:=atStart b in let z:=atStop b in let start:=pos (startRow b) in
 if ownsRow source l r b then writeOwner w start start else
 if andb (Nat.eqb a z) (match frame (startRow b),codePast (startRow b) with
       None,None=>true|_,_=>false end)
 then if verbatim b then [] else isolate source l r (spans b) [] else
 if andb (andb (andb (Nat.eqb start (endPos b)) (match frame (startRow b) with None=>true|_=>false end)) (verbatim b))
       (orb (sourceOrBound b) (match codePast (startRow b) with None=>true|Some _=>false end))
 then selected (units (startRow b)) (a-start) (z-a)
 else isolate source l r (spans b) (flat_map (perRow w a z start (endPos b)) (visits b)).

Record Window:=window { lo:nat; hi:nat; proposal:Text }.
Definition context source first stop a z win :=
 let left:=a-first in let right:=stop-z in
 let value:=selected (proposal win) left (length (proposal win)-left-right) in
 splice (selected source (lo win) (hi win-lo win)) (a-lo win) (z-a) value.
Record Reader:=reader {
 isolated:Text; live:Text; blocks:list SemanticProgram.ObservedRow;
 inspect:Text->Text*list SemanticProgram.ObservedRow
}.
Definition matches read wire :=
 let '(visible,found):=inspect read wire in
 andb (andb (OwnerPath.equal visible (isolated read)) (OwnerPath.equal visible (live read)))
      (SemanticProgram.matchesRows (blocks read) found).
Fixpoint tryAll source start stop a z read windows fallback:Text :=
 match windows with
 | []=>fallback
 | win::t=>if matches read (context source start stop a z win) then proposal win
           else tryAll source start stop a z read t fallback end.
Definition availableField b:=
 match frame (startRow b) with
 | Some g=>negb (ownsGrid g (atStart b) (atStop b))
 | None=>true end.
Definition bodyGap source start stop w b read candidates :=
 let '(a,z):=zone source start stop (firstRaw b) (lastRaw b) (erased b) in
 let '(l,r):=StructuralProgram.inner a z (firstRaw b) (lastRaw b) (erased b) in
 let put:=StructuralProgram.replaceInside source start stop in
 let general:=tryAll source start stop a z read candidates (put l r (liveGap source l r w b)) in
 match firstField b with
 | None=>general
 | Some c=>if andb (availableField b) (andb (valid c) (ScopeProgram.inside (atStart b) (atStop b) (beginCell c) (endCell c)))
   then match locate start stop (name c) (owners b) with
   | Some field_=>put (rawFirst field_) (rawPast field_) (wholeCell w (name c))
   | None=>let value:=sliceCell w (name c) (atStart b) (atStop b) in
           put l r (if verbatim b then value else isolate source l r (spans b) value)
   end else general
 end.
Definition frameCounts a z b:=
 match slot b,frameSpaces b with
 | Some (l,r),Some counts=>
   if andb (andb (Nat.eqb l a) (Nat.eqb r z))
           (orb (Nat.eqb (atStart b) (atStop b)) (Nat.eqb (length (units (startRow b))) 0))
   then Some counts else None
 | _,_=>None end.
Definition continuationMarker:Text:=@continuation@.
Definition continued:Text:=LF::(continuationMarker++LF::LF::[]).
Definition frameWrite source a z prior count:=
 if Nat.eqb prior count then selected source a (z-a) else
 match count with
 | 0=>continued
 | 1=>BreakProgram.breaks 2
 | _=>BreakProgram.breaks (count+2) end.
Definition publishGap source a z w b read windows :=
 match frameCounts a z b with
 | Some (old,current)=>frameWrite source a z old current
 | None=>if entire a z b then fullWrite w b
         else finish source a b (bodyGap source a z w b read windows)
 end.
"""
