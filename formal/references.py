"""Ownership and scope for declarations. MD4C is the external event source.
A raw row and the visible row held temporarily at the caret need separate
coordinates. The batch of table clients has its own bit indices.
"""
if __package__:
    from .frames import methods, expect, init, returned, early, arrow
    from .viewport import editor_declaration, expr, strip, walk, checked, unique, lower
else:
    from frames import methods, expect, init, returned, early, arrow
    from viewport import editor_declaration, expr, strip, walk, checked, unique, lower


def certifier(body):
    data,guard,_,flags,block,span,text,result=body
    expect(init(data,"bytes"),("encode", "candidate"))
    checked(early(guard,False)==("||",("bytes.isEmpty",),(">",("bytes.size",),("max",))),"MD_SIZE")
    expect(flags,("=","parser.flags","readerFlags"))
    for step,names,value in (
            (block,["enter_block","leave_block"],("construct","int",("!=","type","MD_BLOCK_DOC"))),
            (span,["enter_span","leave_span"],"1"),(text,["text"],"1")):
        for name in names:
            x=strip(step)
            checked(x.get("opcode")=="=","parser callback")
            expect(x["inner"][0],"parser."+name)
            step=x["inner"][1]
        fn=unique(n for n in walk(step) if n.get("kind")=="LambdaExpr")
        returned(unique(fn["inner"][-1]["inner"]),value)
    returned(result,("==",("md_parse",("bytes.constData",),("construct","MD_SIZE",("bytes.size",)),
                           ("&","parser"),"nullptr"),"0"))


def index(m):
    (clear,gaps,before,emptySet,empty,clearStops,guard,copy,scope,data,seen,rows,continuations,
     at,rank,lists,pos,loop,origin,edges,scratch,reset,groups,rebase)=m["bind"]
    expect(clear,("this.past.clear",))
    expect(gaps,("this.gaps.clear",))
    expect(init(before,"before"),("exchange","this.joined",("defaultValue","QHash<int, int>")))
    expect(init(emptySet,"empty"),("exchange","this.silent",("defaultValue","QSet<int>")))
    expect(empty,("this.definitions.clear",))
    expect(guard["inner"][0],("&&",("&&",("!","hasRepair"),("operator==",("construct","QStringView","source"),"body")),
                              ("!",("source.contains","91","default"))))
    returned(guard["inner"][1],None)
    expect(init(copy,"input"),"source")
    expect(clearStops,("this.displayStops.clear",))
    returned(unique(m["displayEnd"]),("this.displayStops.value","lf","lf"))
    condition,collect=scope["inner"]
    checked(condition["opcode"]=="||","inspect display spans even without a literal row")
    expect(condition["inner"][0],"hasRepair")
    _,literals,mask,row_rank,displays=collect["inner"]
    expect(init(literals,"literals"),("mapped","source","formulas"))
    expect(init(row_rank,"row"),"0")
    expect(displays["inner"][1]["inner"][0]["inner"][-1],("as_const","formulas"))
    skip,overlap,lf,record=displays["inner"][-1]["inner"]
    valid=("<","row",("literals.size",))
    expect(skip["inner"][0],("&&",valid,("<=",(("literals.at","row"),"end"),"f.first")))
    expect(skip["inner"][1],("++","row"))
    expect(overlap["inner"][0],("&&",valid,("<",(("literals.at","row"),"first"),"f.end")))
    checked(overlap["inner"][1]["kind"]=="ContinueStmt","literal formula")
    owned=((("construct","QStringView","source"),"sliced"),"f.first",("-","f.end","f.first"))
    expect(init(lf,"lf"),((owned,"indexOf"),"10","default","default"))
    expect(record["inner"][0],(">=","lf","0"))
    expect(record["inner"][1],("this.displayStops.insert",("+","f.first",("construct","int","lf")),"f.end"))
    expect(mask["inner"][0],"hasRepair")
    scan=unique(mask["inner"][1]["inner"])
    expect(scan["inner"][1]["inner"][0]["inner"][-1],"literals")
    cell,fill=scan["inner"][-1]["inner"]
    expect(cell["inner"][0],"range.cell")
    checked(cell["inner"][1]["kind"]=="ContinueStmt","preserve table frame")
    expect(fill,("fill_n",("+",("input.begin",),"range.first"),("-","range.end","range.first"),"32"))
    expect(init(data,"bytes"),("encode", "input"))
    checked(list(map(expr,init(seen,"observed")["inner"]))==["bytes","default"],"same spelling")
    expect(init(rows,"rows"),("input.split","10","default","default"))
    expect(init(continuations,"continued"),("observed.continuations","rows",False))
    expect(init(pos,"pos"),"0")
    expect(init(loop["inner"][0],"i"),"0")
    more=("<","i",("rows.size",))
    expect(loop["inner"][2],more)
    row,trim,ordinary,first,begin_,run,candidate,colon,gate,retry,miss,ranges,save,sep=loop["inner"][-1]["inner"]
    expect(init(row,"row"),("rows.at","i"))
    expect(init(trim,"trimmed"),((("construct","QStringView","row"),"trimmed"),))
    expect(ordinary["inner"][0],("||",("observed.visible","i"),("!",("trimmed.startsWith","91"))))
    expect(run["inner"][0],("&&",("&&",more,("!",("observed.visible","i"))),
                            ("!",((((("rows.at","i"),"trimmed"),),"isEmpty"),))))
    for step,size in ((ordinary,("row.size",)),(run,((("rows.at","i"),"size"),))):
        advance,inc,*rest=step["inner"][1]["inner"]
        expect(advance,("+=","pos",("+",("construct","int",size),"1")))
        expect(inc,("++","i"))
        checked([node["kind"] for node in rest]==(["ContinueStmt"] if step is ordinary else []),"next raw row")
    expect(init(first,"first"),"pos")
    expect(init(candidate,"candidate"),((("construct","QStringView","source"),"sliced"),
                                        "first",("-",("-","pos","first"),"1")))
    expect(init(begin_,"begin"),"i")
    op,mark,left_,right_=init(colon,"colon")["inner"]
    expect(op,"candidate.indexOf")
    checked([n["value"] for n in walk(mark) if n.get("kind")=="StringLiteral"]==['u"]:"'],"definition marker")
    expect(left_,"default")
    expect(right_,"default")
    expect(gate["inner"][0],("<","colon","0"))
    checked(gate["inner"][1]["kind"]=="ContinueStmt","no candidate in hidden run")
    extent=("+","colon","2")
    checked(retry["kind"]=="WhileStmt","descending prefix search")
    expect(retry["inner"][0],("&&",(">=",("candidate.size",),extent),("!",("definitionsOnly","candidate"))))
    dec,width,trim=retry["inner"][1]["inner"]
    expect(dec,("--","i"))
    expect(width,("-=","pos",("+",("construct","int",((("rows.at","i"),"size"),)),"1")))
    expect(trim,("operator=","candidate",("candidate.first",("qMax","0",("-",("-","pos","first"),"1")))))
    expect(miss["inner"][0],("<",("candidate.size",),extent))
    next_,offset,skip=miss["inner"][1]["inner"]
    expect(next_,("=","i",("+","begin","1")))
    expect(offset,("=","pos",("+",("+","first",("construct","int",("row.size",))),"1")))
    checked(skip["kind"]=="ContinueStmt","a rejected head cannot skip later definitions")
    begin,_,test,_,body=ranges["inner"]
    expect(init(begin,"at"),"first")
    expect(test,("<","at","pos"))
    newline,end,put,advance=body["inner"]
    expect(init(newline,"lf"),("source.indexOf","10","at","default"))
    expect(init(end,"end"),("if",("<","lf","0"),"pos",("+",("construct","int","lf"),"1")))
    expect(put,("this.past.insert","at","end"))
    expect(advance,("=","at","end"))
    expect(save,("operator+=","this.definitions","candidate"))
    op,dest,separator=strip(sep)["inner"]
    expect(op,"operator+=")
    expect(dest,"this.definitions")
    checked([n["value"] for n in walk(separator) if n.get("kind")=="StringLiteral"]==['u"\\n\\n"'],"separator")
    returned(unique(m["skip"]),("this.past.value","start","start"))
    checked([(x["name"],expr(x["inner"][0])) for x in origin["inner"]]==
            [("start","0"),("head",("-","1"))],"no pending group")
    initial,_,limit,advance,body=edges["inner"]
    nxt=("+","i","1")
    expect(init(initial,"i"),"0")
    expect(limit,("<",nxt,("rows.size",)))
    expect(advance,("++","i"))
    def size(i):
        return ("construct","int",((("rows.at",i),"size"),))
    def blank(i):
        return ((((("rows.at",i),"trimmed"),),"isEmpty"),)
    lf,soft,decision,move=body["inner"]
    expect(init(soft,"soft"),("&&",("observed.softBreak","i"),("||",("!",("proseLine",("rows.at","i"))),
                     ("!",("proseLine",("rows.at",nxt))))))
    expect(init(lf,"lf"),("+","start",size("i")))
    join,yes,no=decision["inner"]
    fields=("&&",("&&",("||",("continued.testBit","i"),"soft"),("!",("this.past.contains","start"))),
                   ("!",("this.past.contains",("+","lf","1"))))
    expect(join,("&&",("&&",fields,("!",blank("i"))),("!",blank(nxt))))
    fresh,publish=yes["inner"]
    expect(fresh["inner"][0],("<","head","0"))
    expect(fresh["inner"][1],("=","head","lf"))
    expect(publish,("this.joined.insert","head",("+",("+","lf","1"),size(nxt))))
    expect(no,("=","head",("-","1")))
    expect(move,("=","start",("+","lf","1")))
    returned(unique(m["continuation"]),("this.joined.value","lf","lf"))
    returned(unique(m["hasPayload"]),("!",("this.silent.contains","first")))
    returned(unique(m["adjacent"]),("||",("==",("+","lf","1"),"start"),
            ("==",("this.gaps.value","lf",("-","1")),"start")))
    expect(init(at,"at"),"0")
    expect(init(rank,"rank"),"0")
    expect(lists["inner"][1]["inner"][0]["inner"][-1],("observed.listScopes",))
    previous,scan=lists["inner"][-1]["inner"]
    expect(init(previous,"previous"),("-","1"))
    expect(scan["inner"][0],("<=","rank","span.last"))
    row,live,step,advance=scan["inner"][1]["inner"]
    expect(init(row,"row"),("rows.at","rank"))
    expect(live["inner"][0],("&&",(">=","rank","span.first"),("!",((("row.trimmed",),"isEmpty"),))))
    bridge,save=live["inner"][1]["inner"]
    expect(bridge["inner"][0],("&&",(">=","previous","0"),("<",("+","previous","1"),"at")))
    expect(bridge["inner"][1],("this.gaps.insert","previous","at"))
    width=("construct","int",("row.size",))
    expect(save,("=","previous",("+","at",width)))
    expect(step,("+=","at",("+",width,"1")))
    expect(advance,("++","rank"))
    expect(reset,("=","start","0"))
    visibility(groups,rebase,size,blank)
    guard,add=m["contextual"]
    checked(early(guard,"part")==("||",("this.definitions.isEmpty",),("!",("part.contains","91","default"))),
            "context for clients only")
    returned(add,("operator+","this.definitions","part"))


def visibility(groups,rebase,size,blank):
    lf,last,literal,flags,position,cycle,check,move=groups["inner"][-1]["inner"]
    expect(init(lf,"lf"),("+","start",size("i")))
    expect(init(last,"last"),("this.continuation","lf"))
    expect(init(literal,"literal"),blank("i"))
    checked([(n["name"],expr(n["inner"][0])) for n in flags["inner"]]==
            [("glyph",False),("markup",False)],"new event group")
    expect(init(position,"end"),"start")
    held,limit=cycle["inner"]
    glyph,part,markup,take,step=held["inner"]
    expect(glyph,("|=","glyph",("observed.glyph","i")))
    expect(init(part,"part"),("rows.at","i"))
    expect(markup,("|=","markup",("||",("||",("observed.visible","i"),("part.contains","91","default")),
           ("&&",("!",("part.isEmpty",)),((("part.front",),"isSpace"),)))))
    expect(take,("+=","end",("+",size("i"),"1")))
    expect(step,("++","i"))
    expect(limit,("<=","end","last"))
    expect(check["inner"][0],("&&",("&&",("!","literal"),("!","glyph")),("!",("this.past.contains","start"))))
    query,hide=check["inner"][1]["inner"]
    expect(query["inner"][0],"markup")
    _,classified,read,observed=query["inner"][1]["inner"]
    expect(init(classified,"classified"),("defaultValue","const Markdown::SourceLines"))
    expect(read,("read",("fragment.get",),("this.contextual",("source.mid","start",("-","last","start"))),
           ("defaultValue","const std::function<void (int)>"),("&","classified")))
    expect(observed,("=","glyph",("&&",(">",(arrow("fragment","characterCount"),),"1"),
            ("!",("horizontalRule",(arrow("fragment","begin"),))))))
    expect(hide["inner"][0],("!","glyph"))
    start,_,bounds,_,body=hide["inner"][1]["inner"]
    expect(init(start,"at"),"start")
    expect(bounds,("<=","at","last"))
    put,nl,stop,next_=body["inner"]
    expect(put,("this.silent.insert","at"))
    expect(init(nl,"nl"),("source.indexOf","10","at","default"))
    expect(stop["inner"][0],("<","nl","0"))
    checked(stop["inner"][1]["kind"]=="BreakStmt","terminal row")
    expect(next_,("=","at",("+",("construct","int","nl"),"1")))
    expect(move,("=","start","end"))
    expect(rebase["inner"][0],("&&","retained","hasRepair"))
    scan=unique(rebase["inner"][1]["inner"])
    start,_,bounds,_,body=scan["inner"]
    expect(init(start,"pos"),"0")
    expect(bounds,("<","pos",("source.size",)))
    newline,end,owner,carry,step=body["inner"]
    expect(init(newline,"nl"),("construct","int",("source.indexOf","10","pos","default")))
    expect(init(end,"end"),("if",("<","nl","0"),("construct","int",("source.size",)),"nl"))
    expect(init(owner,"run"),("retained.containing","pos"))
    expect(carry["inner"][0],("&&","run.length",("<=","end",("+","run.start","run.length"))))
    original,lf,stop,check,empty=carry["inner"][1]["inner"]
    expect(init(original,"original"),("+","run.original",("-","pos","run.start")))
    expect(init(lf,"lf"),("+","original",("-","end","pos")))
    expect(init(stop,"stop"),("before.value","lf","lf"))
    expect(check["inner"][0],("<=","stop",("+","run.original","run.length")))
    direct,erase,put=unique(check["inner"][1]["inner"])["inner"]
    expect(direct,("==","stop","lf"))
    expect(erase,("this.joined.remove","end"))
    expect(put,("this.joined.insert","end",("+","end",("-","stop","lf"))))
    expect(empty["inner"][0],("empty.contains","original"))
    expect(empty["inner"][1],("this.silent.insert","pos"))
    expect(empty["inner"][2],("this.silent.remove","pos"))
    expect(step,("=","pos",("+","end","1")))


def owner(m):
    expect(m["bind"][6],("this.references.bind","source","body",("blocks.any","SourceLine"),"retained"))
    returned(unique(m["adjacent"]),("this.references.adjacent","lf","start"))
    returned(unique(m["contextual"]),("this.references.contextual","part"))
    line,hides=m["hides"]
    expect(init(line,"line"),("this.lineAt",("block.position",)))
    body,raw=arrow("line","body"),arrow("line","raw")
    returned(hides,("&&",("&&",("&&",("line.operator bool",),("==",(body,"first"),("block.position",))),
             ("==",(body,"last"),("-",("+",("block.position",),("block.length",)),"1"))),
             ("==",("this.references.skip",(raw,"first")),("+",(raw,"last"),"1"))))
    scan=m["bindLines"]
    expect(init(scan[6]["inner"][0],"left"),("operator()","next","raw","x",True))
    loop=init(scan[3],"next")["inner"][-1]["inner"][0]
    gate,branch=loop["inner"][1]["inner"][0]["inner"]
    expect(gate,"physical")
    past,hit=branch["inner"]
    expect(init(past,"past"),("this.references.skip","at"))
    expect(hit["inner"][0],("!=","past","at"))
    probe,advance,start,check,resume=hit["inner"][1]["inner"]
    expect(init(probe,"probe"),"y")
    valid=("<","probe",("body.size",))
    expect(advance["inner"][0],("&&",valid,("operator==",("operator[]","body","probe"),"10")))
    expect(advance["inner"][1],("++","probe"))
    expect(init(start,"start"),("exchange","at","past"))
    expect(check["inner"][0],("&&","document",valid))
    current,held=check["inner"][1]["inner"]
    expect(init(current,"b"),("document.findBlock","probe"))
    checked(early(held,("construct","Slice",("fields","start",("-","past","1"))))==
            ("&&",("&&",("&&",("sourceLine","b"),("==",("b.position",),"probe")),
                 ("==",("b.length",),("-","past","start"))),
                 ("operator==",("input.sliced","start",("-",("-","past","start"),"1")),("b.text",))),
            "only the exact held E row owns a visible interval")
    checked(resume["kind"]=="ContinueStmt","hidden row consumed a display rank")
    rows=scan[6]["inner"][-1]["inner"]
    expect(init(rows[3],"silent"),("!",("this.references.hasPayload",arrow("left","first"))))
    expect(rows[4]["inner"][0],("&&",("&&","document",("!","delimiter")),
           ("||",("||","boundary.marker","display"),"silent")))
    peek,take,held=rows[4]["inner"][1]["inner"]
    expect(init(peek,"probe"),"y")
    expect(init(take,"right"),("operator()","next","body","probe","default"))
    a,z=arrow("right","first"),arrow("right","last")
    expect(held["inner"][0],("&&",("&&",("right.operator bool",),("sourceLine",("document.findBlock",a))),
        ("operator==",("body.sliced",a,("-",z,a)),"line")))
    capture,_,move,resume=held["inner"][1]["inner"]
    pair=("this.lines.append",("fields",("operator*","right"),("operator*","left"),*("fieldDefault",)*6))
    expect(capture,pair)
    expect(move,("=","y","probe"))
    checked(resume["kind"]=="ContinueStmt","held row counted twice")
    expect(rows[10]["inner"][0],("&&",("&&",("!","delimiter"),("!","display")),"silent"))
    checked(rows[10]["inner"][1]["inner"][-1]["kind"]=="ContinueStmt","invisible markup consumed a body row")
    expect(init(rows[-5],"right"),("operator()","next","body","y","default"))
    expect(rows[-1],pair)
    gate,carry=rows[11]["inner"]
    expect(gate,("!","delimiter"))
    bound,advance=unique(carry["inner"])["inner"]
    last=arrow("left","last")
    expect(bound,("<",last,("raw.size",)))
    past,check,lf,extend,move=advance["inner"]
    expect(init(past,"past"),("this.references.displayEnd",last))
    expect(check["inner"][0],("||",("<=","past",last),(">","past",("raw.size",))))
    checked(check["inner"][1]["kind"]=="BreakStmt","bounded display")
    expect(init(lf,"lf"),("construct","int",("raw.indexOf","10","past","default")))
    expect(extend,("=",last,("if",("<","lf","0"),("construct","int",("raw.size",)),"lf")))
    expect(move,("=","x",("+",last,"1")))
    handle,body=rows[-3]["inner"]
    boundary=arrow("left","last")
    expect(handle,("&&",("&&",("!","delimiter"),("!","display")),
              ("||",("!","document"),("!",("sourceLine",("document.findBlock",arrow("right","first")))))))
    get,accept=body["inner"]
    expect(init(get,"end"),("this.references.continuation",boundary))
    expect(accept["inner"][0],("&&",(">","end",boundary),("<=","end",("raw.size",))))
    extend,advance=accept["inner"][1]["inner"]
    expect(extend,("=",boundary,"end"))
    expect(advance,("=","x",("+","end","1")))


def payload_guard(body):
    frame,objects=body[4]["inner"][-1]["inner"][:2]
    checked(early(frame,False)==("||",("!",("first.isValid",)),
            ("!=",((("construct","QTextCursor","first"),"currentFrame"),),"root")),"root block")
    return lower(inline_guard(objects),{
        (">=",("f.objectIndex",),"0"):"indexed",
        ("!=",("f.objectType",),"NoObject"):"object",
        ("f.isImageFormat",):"image"})


def inline_guard(call):
    checked(early(call,False)==("!",("inlineRuns","first")),"list and closed-run ownership")
    guard=editor_declaration("undohistory.h","EditHistory::inlineRuns","FunctionDecl","inlineRuns",definition=True)
    objects,ok=guard["inner"][-1]["inner"]
    returned(ok,True)
    expect(objects["inner"][0],((("block.text",),"contains"),"ObjectReplacementCharacter","default"))
    begin,_,test,inc,runs=unique(objects["inner"][1]["inner"])["inner"]
    expect(init(begin,"it"),("block.begin",))
    expect(test,("!",("it.atEnd",)))
    expect(inc,("operator++","it"))
    fmt,exclude=runs["inner"]
    expect(init(fmt,"f"),((("it.fragment",),"charFormat"),))
    return early(exclude,False)


def check_binding():
    reader=editor_declaration("../document/sourceformat.cpp","SourceFormat::definitionsOnly",
                              "FunctionDecl","definitionsOnly",definition=True)
    certifier(reader["inner"][-1]["inner"])
    index(methods("document/sourceformat.cpp","SourceFormat::References",
                  {"bind":4,"skip":1,"contextual":1,"continuation":1,"displayEnd":1,"hasPayload":1,"adjacent":2}))

def extract_references():
    check_binding()
    owner(methods("editor/bodyowners.h","Logical::BodyOwners",
                  {"bindLines":5,"hides":1,"contextual":1,"bind":5,"adjacent":2}))
    closed=editor_declaration("undohistory.h","EditHistory::closedRun","FunctionDecl","closedRun",definition=True)
    return program+payload_guard(closed["inner"][-1]["inner"])+".\n"


# The bit positions below come from check_tags in scopes.py. Only target
# cells are appended. The extra first LF terminates an ordinary row.
program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender.

Inductive Callback := Document | OtherBlock | Span | Characters.
Fixpoint emptyOutput events :=
  match events with
  | []=>true | Document::more=>emptyOutput more | _=>false
  end.
Record Run := observed {
  spelling:Text; hasMarker:bool; validSize:bool;
  parsed:bool; events:list Callback
}.
Definition accepted r :=
  andb (hasMarker r) (andb (validSize r) (andb (parsed r) (emptyOutput (events r)))).
Definition emitRun r := spelling r ++ LF::LF::[].
Fixpoint bind runs :=
  match runs with
  | []=>[]
  | r::rest=>if accepted r then emitRun r ++ bind rest else bind rest
  end.
Fixpoint catalog runs :=
  match runs with
  | []=>[]
  | r::rest=>if accepted r then r::catalog rest else catalog rest
  end.
Fixpoint containsOpen (s:Text) :=
  match s with []=>false | x::xs=>orb (Nat.eqb x 91) (containsOpen xs) end.
Definition contextual runs part :=
  if containsOpen part then bind runs ++ part else part.
Definition nextRaw start (line:Text) := start + (length line + 1).
Fixpoint skips start (ls:list Text) :=
  match ls with
  | []=>start
  | line::rest=>skips (nextRaw start line) rest
  end.
Definition keepHeld sourceLine positionOK lengthOK equalText :=
  andb (andb (andb sourceLine positionOK) lengthOK) equalText.
Definition visiblePart held (line:Text) := if held : bool then [line] else [].
Definition fieldBit (n i:nat) := n+1+2*i.
(* The LF key is absolute. Walk the parser ends once, extending only
   the head of each connected component even before it is projected. *)
Record Edge := edge { nextRow:Text; consecutive:bool; hiddenLeft:bool;
                      hiddenRight:bool; blankLeft:bool; blankRight:bool }.
Definition connects e :=
  andb (andb (andb (andb (consecutive e) (negb (hiddenLeft e)))
                         (negb (hiddenRight e))) (negb (blankLeft e))) (negb (blankRight e)).
Definition put (m:nat->nat) head stop point :=
  if Nat.eqb point head then stop else m point.
Fixpoint link (m:nat->nat) (head:option nat) lf edges :=
  match edges with
  | []=>m
  | e::more=>
     let stop:=lf+1+length (nextRow e) in
     if connects e then
       let first:=match head with None=>lf | Some k=>k end in
       link (put m first stop) (Some first) stop more
     else link m None stop more
  end.
Definition extend (m:nat->nat) limit lf (fence math held:bool) :=
  if andb (andb (negb fence) (negb math)) (negb held) then
    let stop:=m lf in
    if andb (Nat.ltb lf stop) (Nat.leb stop limit) then stop else lf
  else lf.
Definition maskRow (s:Text) := map (fun _=>32) s.
Definition receiptEnd (receipt:option (nat*nat*nat*nat)) :=
  match receipt with Some (a,_,count,_)=>Some (a+count) | None=>None end.
Fixpoint packFields {A} (separator:A) xs :=
  match xs with []=>[] | x::rest=>separator::x::packFields separator rest end.
Fixpoint lookup {A} (xs:list A) i :=
  match xs,i with
  | [],_=>None | x::_,0=>Some x | _::rest,S n=>lookup rest n end.
Definition externalRun (indexed object image:bool) :=
"""


def extract_search():
    check_binding()
    return search


# The C++ loop shortens a view, never the document. Work in row counts
# until accepting a prefix. ReferenceSelection proves the conversion
# back to widths, including a missing final LF, and skipping markerless
# runs or prefixes that no longer include the earliest ]: marker.
search="""From Corelib Require Import Lists.ListDef.
Require Import EditRender SourceLex SourceBlocks ReferenceProgram.
Require InlineScope CallbackProgram ParserBytesProgram.

Record Line := line { data:Text; ink:bool }.
Definition invisible l:=andb (negb (ink l)) (negb (blank (data l))).
Definition head l:=andb (negb (ink l)) (headIs (Nat.eqb 91) (leftTrim (data l))).
Fixpoint limit ls :=
 match ls with []=>0 | l::t=>if invisible l then S (limit t) else 0 end.
Definition textOf ls:=physicalText (map data ls).
Definition marker:=InlineScope.hasPair 58.
Definition exactRun read s :=
 let bs:=ParserBytesProgram.encode s in
 let reply:=CallbackProgram.parse read bs in
 observed s (marker s) (andb (negb (isEmpty bs)) (CallbackProgram.fits 32 (length bs)))
          (CallbackProgram.ok reply) (map CallbackProgram.callback (CallbackProgram.delivered reply)).
Definition offer read ls n:=exactRun read (textOf (firstn n ls)).
Fixpoint longest read ls n :=
 match n with
 | 0=>0
 | S m=>let r:=offer read ls n in
   if hasMarker r then if accepted r then n else longest read ls m else 0 end.
Definition select read ls :=
 match ls with
 | []=>0
 | l::_=>if head l then longest read ls (limit ls) else 0
 end.
Fixpoint harvest read fuel ls :=
 match fuel,ls with
 | 0,_ | _,[]=>[]
 | S n,l::t=>
   if head l then
    let k:=limit ls in
    if marker (textOf (firstn k ls)) then
      match longest read ls k with
      | 0=>harvest read n t
      | S m=>offer read ls (S m)::harvest read n (skipn m t) end
    else harvest read n (skipn k ls)
   else harvest read n t
 end.
Definition scan read ls:=harvest read (length ls) ls.
Definition seen first es :=
 any (fun r=>Nat.eqb (CallbackProgram.rowBegin r) first) es.
Fixpoint rowsOf es first ls :=
 match ls with
 | []=>[]
 | s::t=>line s (seen first es)::rowsOf es (first+length (ParserBytesProgram.encode s)+1) t
 end.
Definition prepare read raw :=
 let bs:=ParserBytesProgram.encode raw in
 rowsOf (CallbackProgram.collect read bs) 0 (physical raw).
Definition declarations read raw := scan read (prepare read raw).
"""
