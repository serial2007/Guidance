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
    expect(init(data,"bytes"),("candidate.toUtf8",))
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
    clear,forget,empty,guard,copy,mask,data,seen,rows,continuations,pos,loop,origin,edges=m["bind"]
    expect(clear,("this.past.clear",))
    expect(forget,("this.joined.clear",))
    expect(empty,("this.definitions.clear",))
    def no_marker(n,source):
        n=strip(n)
        checked(n.get("opcode")=="!","absent ]:")
        fn,lit,flags=strip(unique(n["inner"]))["inner"]
        expect(fn,source+".contains")
        checked([i.get("value") for i in walk(lit) if i.get("kind")=="StringLiteral"]==['u"]:"'],"marker")
        expect(flags,"default")
    expect(guard["inner"][0],("&&",("!",("source.contains","91","default")),
                              ("!",("source.contains","96","default"))))
    returned(guard["inner"][1],None)
    expect(init(copy,"input"),"source")
    expect(mask["inner"][0],"hasRepair")
    scan=unique(mask["inner"][1]["inner"])
    expect(scan["inner"][1]["inner"][0]["inner"][-1],("damaged","source","default"))
    cell,fill=scan["inner"][-1]["inner"]
    expect(cell["inner"][0],"range.cell")
    checked(cell["inner"][1]["kind"]=="ContinueStmt","preserve table frame")
    expect(fill,("fill_n",("+",("input.begin",),"range.first"),("-","range.end","range.first"),"32"))
    expect(init(data,"bytes"),("input.toUtf8",))
    checked(list(map(expr,init(seen,"observed")["inner"]))==["bytes","default"],"same spelling")
    expect(init(rows,"rows"),("input.split","10","default","default"))
    expect(init(continuations,"continued"),("observed.continuations","rows"))
    expect(init(pos,"pos"),"0")
    expect(init(loop["inner"][0],"i"),"0")
    more=("<","i",("rows.size",))
    expect(loop["inner"][2],more)
    row,trim,ordinary,first,run,candidate,gate,ranges,save,sep=loop["inner"][-1]["inner"]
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
    test,skip=gate["inner"]
    test=strip(test)
    checked(test.get("opcode")=="||" and skip["kind"]=="ContinueStmt","gate")
    no_marker(test["inner"][0],"candidate")
    expect(test["inner"][1],("!",("definitionsOnly","candidate")))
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
    lf,decision,move=body["inner"]
    expect(init(lf,"lf"),("+","start",size("i")))
    join,yes,no=decision["inner"]
    fields=("&&",("&&",("continued.testBit","i"),("!",("this.past.contains","start"))),
                   ("!",("this.past.contains",("+","lf","1"))))
    expect(join,("&&",("&&",fields,("!",blank("i"))),("!",blank(nxt))))
    fresh,publish=yes["inner"]
    expect(fresh["inner"][0],("<","head","0"))
    expect(fresh["inner"][1],("=","head","lf"))
    expect(publish,("this.joined.insert","head",("+",("+","lf","1"),size(nxt))))
    expect(no,("=","head",("-","1")))
    expect(move,("=","start",("+","lf","1")))
    returned(unique(m["continuation"]),("this.joined.value","lf","lf"))
    guard,add=m["contextual"]
    checked(early(guard,"part")==("||",("this.definitions.isEmpty",),("!",("part.contains","91","default"))),
            "context for clients only")
    returned(add,("operator+","this.definitions","part"))


def owner(m):
    expect(m["bind"][6],("this.references.bind","source",("blocks.any","SourceLine")))
    returned(unique(m["contextual"]),("this.references.contextual","part"))
    line,hides=m["hides"]
    expect(init(line,"line"),("this.lineAt",("block.position",)))
    body,raw=arrow("line","body"),arrow("line","raw")
    returned(hides,("&&",("&&",("&&",("line.operator bool",),("==",(body,"first"),("block.position",))),
             ("==",(body,"last"),("-",("+",("block.position",),("block.length",)),"1"))),
             ("==",("this.references.skip",(raw,"first")),("+",(raw,"last"),"1"))))
    scan=m["bindLines"]
    expect(init(scan[5]["inner"][0],"left"),("operator()","next","raw","x",True))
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
    handle,body=scan[5]["inner"][-1]["inner"][-2]["inner"]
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
    expect(objects["inner"][0],((("first.text",),"contains"),"ObjectReplacementCharacter","default"))
    begin,_,test,inc,runs=unique(objects["inner"][1]["inner"])["inner"]
    expect(init(begin,"it"),("first.begin",))
    expect(test,("!",("it.atEnd",)))
    expect(inc,("operator++","it"))
    fmt,exclude=runs["inner"]
    expect(init(fmt,"f"),((("it.fragment",),"charFormat"),))
    return lower(early(exclude,False),{
        (">=",("f.objectIndex",),"0"):"indexed",
        ("!=",("f.objectType",),"NoObject"):"object",
        ("f.isImageFormat",):"image"})


def extract_references():
    reader=editor_declaration("../document/sourceformat.cpp","SourceFormat::definitionsOnly",
                              "FunctionDecl","definitionsOnly",definition=True)
    certifier(reader["inner"][-1]["inner"])
    index(methods("document/sourceformat.cpp","SourceFormat::References",
                  {"bind":2,"skip":1,"contextual":1,"continuation":1}))
    owner(methods("editor/bodyowners.h","Logical::BodyOwners",
                  {"bindLines":5,"hides":1,"contextual":1,"bind":4}))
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
