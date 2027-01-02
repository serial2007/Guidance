"""Lower recovery branches after the source grant is fixed.

The lexical map, observations of cells and Qt blocks, and generation
of the proposals remain separate inputs. No proposal supplies its own
left or right source grant.
"""
import json
if __package__:
    from .frames import checked, expect, expr, early, returned, init, strip, unique, methods
    from .viewport import walk, editor_declaration
else:
    from frames import checked, expect, expr, early, returned, init, strip, unique, methods
    from viewport import walk, editor_declaration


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


def blocks(route):
    full,owner,_,plain,old,raw,value,loop,finish=route
    same=("operator==","first","last")
    lo=("==","start",("first.position",))
    hi=("==","stop",("-",("+",("first.position",),("first.length",)),"1"))
    root=("!",((("construct","QTextCursor","first"),"currentTable"),))
    left=("||",("==","left","0"),("operator==",("this.markdown.at",("-","left","1")),"10"))
    right=("||",("==","right",("this.markdown.size",)),("operator==",("this.markdown.at","right"),"10"))
    expect(init(full,"fullRow"),("&&",("&&",("&&",("&&",("&&",same,lo),hi),root),left),right))
    checked(early(owner,("writeOwner","first","first","this.page.pureMarkdown"))==
            ("&&",("&&","fullRow",("!",("verbatim","first"))),("!",("bodyLine","first"))),
            "structural paragraph with both raw and visible edges")
    expect(init(plain,"pure"),"this.page.pureMarkdown")
    expect(init(old,"old"),("this.bodyOwners.sourceLineAt","left"))
    checked(early(raw,((("first.text",),"mid"),("-","start",("first.position",)),("-","stop","start")))==
            ("&&",("&&",("&&",same,root),("verbatim","first")),
             ("||",("||",("sourceLine","first"),("&&",("old.operator bool",),(("operator->","old"),"fence"))),
              ("!",((("completeCode","first","start","stop"),"isValid"),)))),"one literal")
    expect(init(value,"value"),("defaultValue","QString"))
    initial,_,test,step,body=loop["inner"]
    expect(init(initial,"b"),"first")
    expect(test,("&&",("b.isValid",),("<=",("b.position",),("last.position",))))
    expect(step,("operator=","b",("b.next",)))
    sep,lo,hi,branch=body["inner"]
    assignment(sep,("operator!=","b","first"),("operator+=","value","10"))
    expect(init(lo,"from"),("qMax","start",("b.position",)))
    expect(init(hi,"past"),("qMin","stop",("-",("+",("b.position",),("b.length",)),"1")))
    table,present,grid,prose=branch["inner"]
    expect(init(table,"table"),((("construct","QTextCursor","b"),"currentTable"),))
    expect(present,"table")
    all_,entire,cell=unique(grid["inner"])["inner"]
    expect(all_,("this.ownsGrid",("*","table"),"start","stop"))
    a,z=(((("table."+side+"CursorPosition",),"block"),) for side in ("first","last"))
    checked(list(map(expr,entire["inner"]))==[("operator+=","value",("writeGridOwner","table","pure")),
            ("operator=","b",z)],"one contiguous table owner")
    checked(list(map(expr,cell["inner"]))==[("operator+=","value",("gridInterval","table","start","stop","pure")),
            ("operator=","b",z)],"single traversal of a partial frame")
    end,valid,whole,other=prose["inner"]
    expect(init(end,"end"),("completeCode","b","start","stop"))
    expect(valid,("end.isValid",))
    checked(list(map(expr,whole["inner"]))==[("operator+=","value",("writeOwner","b","end","pure")),
             ("operator=","b","end")],"one whole code owner")
    middle,complete,edge=other["inner"]
    expect(middle,("&&",("&&",("operator!=","b","first"),("!",("verbatim","b"))),
          ("||",("operator!=","b","last"),("&&",("!",("bodyLine","b")),
             ("==","past",("-",("+",("b.position",),("b.length",)),"1"))))))
    expect(unique(complete["inner"]),("operator+=","value",("writeOwner","b","b","pure")))
    expect(edge["inner"][0],("<","from","past"))
    expect(unique(edge["inner"][1]["inner"]),("operator+=","value",("writeInlineSlice","b","from","past","pure")))
    returned(finish,("isolateCellMarkup","this.markdown","left","right",("move","value")))


def lower(m):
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
    call=strip(unique(m["publishOwnedBody"])["inner"][0])["inner"]
    checked(list(map(expr,call[:-1]))==["publishGaps",("rect",),"this.committed",
            "this.bodyBaseline.visible",("text.size",),("&","map"),"rich"],"same visible basis")
    returned(unique(strip(call[-1])["inner"][-1]["inner"]),("this.bodyGapSpelling","input","text","owners"))
    return PROGRAM.replace("@alphabet@", "::".join(map(str,map(ord,alphabet)))+"::[]")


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
                         isolateCellMarkup=4,publishOwnedBody=4)))


PROGRAM = """From Corelib Require Import Lists.ListDef.
Require Import EditRender Native Kernel MiddleProgram CellSpellingProgram.
Require TableWire TableDocument GapBinding OwnerPath ScopeProgram RecoveryPath StructuralProgram SemanticProgram CodeStream.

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
Record Row:=line { pos:nat; units:Text; fragments:list Fragment; frame:option Grid; codePast:option nat; opaque:bool; ordinaryRow:bool }.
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
 (if Nat.eqb (pos b) first then [] else [LF])++deliver w start stop first last_ b.
Record Body:=body {
 atStart:nat; atStop:nat; erased:bool; firstRaw:option nat; lastRaw:option nat;
 startRow:Row; endPos:nat; verbatim:bool; sourceOrBound:bool; visits:list Row;
 firstField:option Cell; spans:RecoveryPath.CodeEdges; owners:list Address
}.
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
 if ownsRow source l r b then writeOwner w start start else\n if Nat.eqb a z then if verbatim b then [] else isolate source l r (spans b) [] else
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
"""
