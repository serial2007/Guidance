"""Extract the owner planner upstream of freezeLoop.

The line index and the observations of Qt blocks / tables are read-only.
No selected raw range, applicability flag or spelling comes from the caller.
"""
if __package__:
    from .frames import methods, expect, init, early, returned, arrow
    from .viewport import checked, expr, lower, unique
else:
    from frames import methods, expect, init, early, returned, arrow
    from viewport import checked, expr, lower, unique


def extract_receipt_plan():
    m=methods("editor/editor.h","Logical::EditedBlocks",{"plan":4,"replacement":7,"resolve":6})
    m.update(methods("editor/editor.h","Logical::EditedBlocks::Block",{"contains":4}))
    m.update(methods("editor/bodyowners.h","Logical::BodyOwners",{"lineAt":1,"frame":2,"frameEnd":2}))
    return receipt_plan(m)


def variables(statement, *pairs):
    checked([(x["name"],expr(x["inner"][-1])) for x in statement["inner"]]==list(pairs),pairs)


def option(kind):
    return ("defaultValue","std::optional<"+kind+">")


def cell(block):
    return ((("construct","QTextCursor",block),"currentTable"),)


def line_at(m):
    find,guard,done=m["lineAt"]
    op,start,end,body,compare=init(find,"it")["inner"]
    expect(op,"lower_bound")
    expect(start,("this.lines.cbegin",))
    expect(end,("this.lines.cend",))
    expect(body,"body")
    test=expr(unique(unique(compare["inner"][-1]["inner"])["inner"]))
    less=lower(test,{("<","line.body.last","pos"):"(Nat.ltb (bodyEnd itemRow) pos)"})
    skip=lower(early(guard,option("Line")),{
        ("operator==","it",("this.lines.cend",)):"false",
        ("<","body",(arrow("it","body"),"first")):"(Nat.ltb pos (bodyStart itemRow))"})
    returned(done,("operator*","it"))
    return f"""(* Semantics of lower_bound on the partitioned old line index. *)
Fixpoint readLine (rows:list SourceLine) pos :=
 match rows with
 | [] => None
 | itemRow::more => if {less} then readLine more pos
                else if {skip} then None else Some itemRow
 end.
"""


def replacement(m):
    guard,start,old,check,ends,grids,gate,send=m["replacement"]
    none=option("Block")
    bad=lower(early(guard,none),{
        (">=","a","z"):"(Nat.leb z a)", ("<",("-","q","p"),"2"):"(Nat.ltb (q-p) 2)",
        ("operator!=",("doc.characterAt","p"),("construct","QChar","64976")):"(negb (Nat.eqb (get (visible view) p) openFrame))",
        ("operator!=",("doc.characterAt",("-","q","1")),("construct","QChar","64977")):"(negb (Nat.eqb (get (visible view) (q-1)) closeFrame))"})
    expect(init(start,"start"),("+","a",("construct","int",("operator==",("base.text.at","a"),"10"))))
    expect(init(old,"old"),("owners.lineAt","start"))
    wrong=lower(early(check,none),{("old.operator bool",):"true",arrow("old","fence"):"(fenced itemRow)",
        (">=","start","z"):"(Nat.leb z start)",
        ("!=",(arrow("old","body"),"first"),"start"):"(negb (Nat.eqb (bodyStart itemRow) start))",
        ("!=",(arrow("old","body"),"last"),"z"):"(negb (Nat.eqb (bodyEnd itemRow) z))"})
    variables(ends,("first",("doc.findBlock",("+","p","1"))),("last",("doc.findBlock",("-","q","1"))))
    variables(grids,("left",cell("first")),("right",cell("last")))
    detached=lower(early(gate,none),{"left":"true","right":"true",
        ("!=",("left.firstPosition",),("+","p","1")):"(negb (Nat.eqb (gridFirst l) (p+1)))",
        ("!=",("right.lastPosition",),("-","q","1")):"(negb (Nat.eqb (gridLast h) (q-1)))",
        ("!=",("left.parentFrame",),("doc.rootFrame",)):"(negb (rooted l))",
        ("!=",("right.parentFrame",),("doc.rootFrame",)):"(negb (rooted h))"})
    returned(send,("construct","Block",("fields",arrow("old","raw"),("fields","a","z"),
                        ("fields","p","q"),"first","last",True)))
    return f"""Definition openFrame:=64976.
Definition closeFrame:=64977.
Definition paraStart view a := a+(if Nat.eqb (get (baseline view) a) LF then 1 else 0).
Definition badEdges view a z p q := {bad}.
Definition wrongLine itemRow start z := {wrong}.
Definition detachedGrid l h p q := {detached}.
Definition replacement view a z p q :=
 if badEdges view a z p q then None else
 let start:=paraStart view a in
 match readLine (lines view) start with
 | None=>None
 | Some itemRow=>if wrongLine itemRow start z then None else
   match tableAt view (p+1),tableAt view (q-1) with
   | Some l,Some h=>if detachedGrid l h p q then None else
       Some (owner (rawLine itemRow) a z p q true)
   | _,_=>None end
 end.
"""


def frame(m):
    find,absent,grid,guard,done=m["frame"]
    expect(init(find,"number"),("this.frames.value","original",("-","1")))
    checked(early(absent,option("Grid"))==("<","number","0"),"no inferred ordinal")
    expect(init(grid,"grid"),("this.index.tables.at","number"))
    mismatch=lower(early(guard,option("Grid")),{
        ("!=","grid.columns",("table.columns",)):"(negb (Nat.eqb (columns stored) (gridColumns live)))",
        ("!=","grid.rows",("table.rows",)):"(negb (Nat.eqb (rows stored) (gridRows live)))"})
    returned(done,("construct","Grid",("fields","number",("this.index.starts.at","grid.first"))))
    bound,bad,read,last=m["frameEnd"]
    expect(init(bound,"bound"),("this.frame","original","table"))
    checked(early(bad,("-","1"))==("!",("bound.operator bool",)),"frame end needs same grid")
    expect(init(read,"grid"),("this.index.tables.at",arrow("bound","ordinal")))
    returned(last,("-",("this.index.starts.at",("+",("+","grid.first","grid.rows"),"1")),"1"))
    return f"""Definition frameMismatch stored live := {mismatch}.
Definition frameRange view edge live :=
 match oldGrid view edge with
 | None=>None
 | Some g=>if frameMismatch g live then None else
   Some (lineOffset view (firstRow g),lineOffset view (firstRow g+rows g+1)-1)
 end.
"""


def resolution(m):
    f=m["resolve"]
    none=option("Block")
    expect(init(f[0],"first"),("doc.findBlock","point"))
    invalid=lower(early(f[1],none),{("first.isValid",):"(validRow b)",("sourceLine","first"):"(literalRow b)",
            cell("first"):"(hasFrame view p)",
            (">=",("-",("+",("first.position",),("first.length",)),"1"),"newEnd"):"(Nat.leb q (blockEnd b))"})
    table,condition,branch=f[2]["inner"]
    expect(init(table,"table"),cell("first"))
    expect(condition,"table")
    edges,original,order,find,absent,last,bad,send=branch["inner"]
    variables(edges,("left",("-",("table.firstPosition",),"1")),("right",("table.lastPosition",)))
    variables(original,("edge",("base.original","left")),("limit",("base.original","right")))
    checked(early(order,none)==("||",("<","edge","0"),("<=","limit","edge")),"ordered original frame")
    expect(init(find,"frame"),("owners.frame","edge",("*","table")))
    checked(early(absent,none)==("!",("frame.operator bool",)),"bound old frame")
    expect(init(last,"end"),("owners.frameEnd","edge",("*","table")))
    checked(early(bad,none)==("<=","end",arrow("frame","start")),"positive old frame")
    returned(send,("construct","Block",("fields",("fields",arrow("frame","start"),"end"),
        ("fields",("+","edge","1"),"limit"),("fields",("+","left","1"),"right"),
        ((("table.firstCursorPosition",),"block"),),((("table.lastCursorPosition",),"block"),),"fieldDefault")))
    expect(init(f[3],"line"),("owners.lineAt","oldPoint"))
    denied=lower(early(f[4],none),{("line.operator bool",):"true",("first.textList",):"(listed b)",
        ((("first.blockFormat",),"intProperty"),"BlockQuoteLevel"):"(inQuote b)",
        ("horizontalRule","first"):"(rule b)"})
    expect(init(f[5],"last"),"first")
    expect(init(f[6],"code"),("code","first"))
    iscode,loops,empty=f[7]["inner"]
    expect(iscode,"code")
    for loop,side,step in zip(loops["inner"],["first","last"],["previous","next"],strict=True):
        pair=[(side+"."+step,),side]
        expect(loop["inner"][0],("sameCodeBlock",*(pair if side=="first" else pair[::-1])))
        expect(loop["inner"][1],("operator=",side,pair[0]))
    scan,blank=empty["inner"]
    test,body=scan["inner"]
    checked(scan["kind"]=="WhileStmt","all new breaks must belong to the same receipt")
    more=lower(expr(test),{("<",("-",("+",("last.position",),("last.length",)),"1"),"newEnd"):
                            "(Nat.ltb (blockEnd current) q)"})
    advance,invalidNext=body["inner"]
    expect(advance,("operator=","last",("last.next",)))
    skip=lower(early(invalidNext,none),{("last.isValid",):"(validRow nxt)",
        (">",("last.position",),"newEnd"):"(Nat.ltb q (blockStart nxt))",("bodyLine","last"):"(isBody nxt)",
        ("last.textList",):"(listed nxt)",("verbatim","last"):"(orb (literalRow nxt) (inCode nxt))",
        cell("last"):"(hasFrame view (blockStart nxt))"})
    blankEnd=lower(early(blank,none),{("==",("first.length",),"1"):"(emptyBlock b)",
        ("==",("last.length",),"1"):"(emptyBlock last)",
        ("first.textList",):"(listed b)", ("last.textList",):"(listed last)",
        ("operator!=","first","last"):"(negb (Nat.eqb (blockStart b) (blockStart last)))",
        arrow("line","fence"):"(fenced itemRow)"})
    variables(f[8],("left",("first.position",)),("right",("-",("+",("last.position",),("last.length",)),"1")))
    expect(init(f[9],"a"),("if","left",("+",("base.original",("-","left","1")),"1"),"0"))
    expect(init(f[10],"z"),("if",("==","right",("-",("doc.characterCount",),"1")),
                            ("construct","int",("base.text.size",)),("base.original","right")))
    checked(early(f[11],none)==("||",("||",("&&","left",("!","a")),("<","z","a")),
                               (">","z",("base.text.size",))),"both bounds retained")
    expect(init(f[12],"source"),arrow("line","raw"))
    fence,block,plain=f[13]["inner"]
    expect(fence,arrow("line","fence"))
    read,guard,select=block["inner"]
    variables(read,("begin",("owners.lineAt","a")),("end",("owners.lineAt","z")))
    def side(key,field,part):
        return (arrow(key,field),part)
    changed=lower(early(guard,none),{("begin.operator bool",):"true",("end.operator bool",):"true",
        arrow("begin","fence"):"(fenced l)",arrow("end","fence"):"(fenced r)",
        ("!=",side("begin","enclosure","first"),side("line","enclosure","first")):
          "(negb (Nat.eqb (fst (enclosure l)) (fst (enclosure itemRow))))",
        ("!=",side("end","enclosure","last"),side("line","enclosure","last")):
          "(negb (Nat.eqb (snd (enclosure r)) (snd (enclosure itemRow))))",
        ("!=",side("begin","body","first"),"a"):"(negb (Nat.eqb (bodyStart l) a))",
        ("!=",side("end","body","last"),"z"):"(negb (Nat.eqb (bodyEnd r) z))"})
    expect(select,("operator=","source",arrow("line","enclosure")))
    moved=lower(early(plain,none),{("!=",side("line","body","first"),"a"):"(negb (Nat.eqb (bodyStart itemRow) a))",
        ("!=",side("line","body","last"),"z"):"(negb (Nat.eqb (bodyEnd itemRow) z))"})
    returned(f[14],("construct","Block",("fields","source",("fields","a","z"),("fields","left","right"),
                                      "first","last","fieldDefault")))
    return f"""Definition readSourceRange view itemRow a z :=
 if fenced itemRow then
   match readLine (lines view) a,readLine (lines view) z with
   | Some l,Some r=>if {changed} then None else Some (enclosure itemRow)
   | _,_=>None end
 else if {moved} then None else Some (rawLine itemRow).

Definition resolveGrid view g :=
 match gridFirst g with
 | 0=>None
 | S leftEdge=>
   match originalAt (retained view) leftEdge,originalAt (retained view) (gridLast g) with
   | Some edge,Some bound=>if Nat.leb bound edge then None else
      match frameRange view edge g with
      | Some (lo,hi)=>if Nat.leb hi lo then None else
          Some (owner (lo,hi) (edge+1) bound (leftEdge+1) (gridLast g) false)
      | None=>None end
   | _,_=>None end
 end.
Definition hasFrame view p := match tableAt view p with None=>false|Some _=>true end.
Definition emptyBlock b:=Nat.eqb (blockStart b) (blockEnd b).
Definition nextInvalid view q nxt := {skip}.
Fixpoint scanSplit view q current (following:list BlockView) :=
 if {more} then
   match following with
   | []=>None
   | nxt::rest=>if nextInvalid view q nxt then None else scanSplit view q nxt rest
   end
 else Some current.
Definition rowBounds view itemRow b q :=
 if inCode b then Some (codeLimits b) else
 match scanSplit view q b (successors view (blockStart b)) with
 | None=>None
 | Some last=>if {blankEnd} then None else Some (blockStart b,blockEnd last)
 end.
Definition resolveRow view itemRow b q :=
 if {denied} then None else
 match rowBounds view itemRow b q with
 | None=>None
 | Some (l,r)=>
 let x:=match l with 0=>Some 0 | S k=>option_map S (originalAt (retained view) k) end in
 let y:=if Nat.eqb r (length (visible view)) then Some (length (baseline view))
        else originalAt (retained view) r in
 match x,y with
 | Some a,Some z=>
   if orb (Nat.ltb z a) (Nat.ltb (length (baseline view)) z) then None else
   option_map (fun raw=>owner raw a z l r false) (readSourceRange view itemRow a z)
 | _,_=>None end end.
Definition resolve view a p q :=
 let b:=blockAt view p in
 if {invalid} then None else
 match tableAt view p with
 | Some g=>resolveGrid view g
 | None=>match readLine (lines view) a with
         | Some itemRow=>resolveRow view itemRow b q | None=>None end
 end.
"""


def walk_plan(m):
    inside=lower(expr(unique(unique(m["contains"])["inner"])),{
        ("inside","a","z","this.before.first","this.before.last"):"(inside a z (oldStart b) (oldEnd b))",
        ("inside","p","q","this.now.first","this.now.last"):"(inside p q (newStart b) (newEnd b))"})
    bad,blank,initial,fn,loop,finish,result=m["plan"]
    no=option("EditedBlocks")
    guard=lower(early(bad,no),{"doc":"attached",("<","size","0"):"negative",
         ("!=",("base.runs.covered",),("-",("doc.characterCount",),"1")):
            "(negb (Nat.eqb (covered view) (length (visible view))))"})
    expect(init(blank,"plan"),("defaultValue","EditedBlocks"))
    variables(initial,("x","0"),("y","0"))
    descending,empty,seen,find,otherwise,check,least,limit,push,ok=init(fn,"add")["inner"][-1]["inner"]
    reverse=lower(early(descending,False),{("<","z","x"):"(Nat.ltb z a)",("<","q","y"):"(Nat.ltb q p)"})
    checked(early(empty,True)==("!",("edited","x","z","y","q")),"unchanged gap")
    checked(early(seen,True)==("&&",("!",("plan.ranges.isEmpty",)),
        ((("plan.ranges.last",),"contains"),"x","z","y","q")),"reuse only the latest owner")
    expect(init(find,"block"),("replacement","base","owners","doc","x","z","y","q"))
    expect(otherwise["inner"][0],("!",("block.operator bool",)))
    expect(otherwise["inner"][1],("operator=","block",("resolve","base","owners","doc","x","y","q")))
    checked(early(check,False)==("||",("!",("block.operator bool",)),
           ("!",((("operator->","block"),"contains"),"x","z","y","q"))),"both coordinate spaces")
    expect(init(least,"low"),("if",("plan.ranges.isEmpty",),"0",((("plan.ranges.last",),"raw"),"last")))
    raw=(("operator->","block"),"raw")
    checked(early(limit,False)==("!",("ordered","low",(raw,"first"),(raw,"last"),"size")),"old source order")
    expect(push,("plan.ranges.append",("operator*","block")))
    returned(ok,True)
    begin,_,more,inc,body=loop["inner"]
    expect(init(begin,"it"),("base.runs.begin",))
    expect(more,("operator!=","it","nullptr"))
    expect(inc,("operator++","it"))
    read,annotated,advance,move=body["inner"]
    expect(init(read,"r"),("operator*","it"))
    checked(early(annotated,no)==("||",((("it.annotation",),"operator bool"),),
                                  ("!",("operator()","add","r.original","r.start"))),"gaps between retained runs")
    expect(advance,("=","x",("+","r.original","r.length")))
    expect(move,("=","y",("+","r.start","r.length")))
    checked(early(finish,no)==("||",("!",("operator()","add",("construct","int",("base.text.size",)),
                                    ("base.runs.covered",))),("plan.ranges.isEmpty",)),"terminal gap")
    returned(result,"plan")
    return f"""Definition covers b a z p q := {inside}.
Definition descending a z p q := {reverse}.
Definition disabled view attached negative := {guard}.
Definition selectOwner view a z p q :=
 match replacement view a z p q with
 | Some b=>Some b
 | None=>resolve view a p q end.

(* Newest owner first internally. Only the final result is reversed. *)
Definition coveredByLast (stack:list Owner) a z p q :=
 match stack with []=>false | b::_=>covers b a z p q end.
Definition highWater (stack:list Owner) :=
 match stack with []=>0 | b::_=>snd (extent b) end.
Definition addGap view size stack a z p q :=
 if descending a z p q then None else
 if negb (edited a z p q) then Some stack else
 if coveredByLast stack a z p q then Some stack else
 match selectOwner view a z p q with
 | None=>None
 | Some b=>if covers b a z p q then
     if ordered (highWater stack) (fst (extent b)) (snd (extent b)) size
     then Some (b::stack) else None
   else None
 end.
Fixpoint collect view size (runs:list (Retained*bool)) x y stack :=
 match runs with
 | []=>addGap view size stack x (length (baseline view)) y (covered view)
 | (r,tag)::rs=>if tag then None else
     match addGap view size stack x (original r) y (destination r) with
     | None=>None
     | Some next=>collect view size rs (original r+width r) (destination r+width r) next
     end
 end.
Fixpoint unstack (xs:list Owner) := match xs with []=>[] | b::bs=>unstack bs++[b] end.
Definition makePlan view size attached negative :=
 if disabled view attached negative then None else
 match collect view size (retained view) 0 0 [] with
 | Some (b::bs)=>Some (unstack (b::bs))
 | _=>None end.
"""


def receipt_plan(m):
    return """From Corelib Require Import Lists.ListDef.
Require Import EditRender Native Origins BlockWriteProgram.
Record SourceLine := sourceLine {
 bodyStart:nat; bodyEnd:nat; rawLine:nat*nat; fenced:bool; enclosure:nat*nat; finalRow:bool }.
Record TableView := gridView {
 gridFirst:nat; gridLast:nat; gridRows:nat; gridColumns:nat; rooted:bool }.
Record StoredGrid := storedGrid { firstRow:nat; rows:nat; columns:nat }.
(* codeLimits summarizes the maximal sameCodeBlock walk from this block. *)
Record BlockView := blockView {
 validRow:bool; literalRow:bool; listed:bool; inQuote:bool; rule:bool;
 inCode:bool; isBody:bool; blockStart:nat; blockEnd:nat; codeLimits:nat*nat }.
Record View := viewOf {
 baseline:Text; visible:Text; covered:nat; retained:list (Retained*bool);
 lines:list SourceLine; tableAt:nat->option TableView; blockAt:nat->BlockView;
 successors:nat->list BlockView;
 oldGrid:nat->option StoredGrid; lineOffset:nat->nat }.
Record Owner := owner { extent:nat*nat; oldStart:nat; oldEnd:nat;
 newStart:nat; newEnd:nat; replaces:bool }.
Fixpoint originalAt (rs:list (Retained*bool)) i :=
 match rs with
 | []=>None
 | (r,_)::more=>if andb (Nat.leb (destination r) i)
                         (Nat.ltb i (destination r+width r))
    then Some (original r+(i-destination r)) else originalAt more i
 end.
""" + line_at(m)+replacement(m)+frame(m)+resolution(m)+walk_plan(m)
