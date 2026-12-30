"""Lower the speculative part of SourceLines::damaged.

The pending interval starts at the physical opener. Peeking stops at a
matching close, an ancestor failure, or EOF. The generated role machine
peeks first instead of writing opaque[] retroactively: the C++ speculative
path has no intervening writes to other rows. Check that invariant too.
"""
if __package__:
    from .frames import methods, init, expect, returned, early, arrow
    from .viewport import checked, expr, strip, unique, walk
else:
    from frames import methods, init, expect, returned, early, arrow
    from viewport import checked, expr, strip, unique, walk


def skip(n, condition):
    gate, action=n["inner"]
    expect(gate,condition)
    checked(action["kind"]=="ContinueStmt","speculation must not publish early")


def extract_matching(b):
    split, at, initial, detect=b[5:9]
    expect(split["inner"][1]["inner"][0]["inner"][-1],
           ((("construct","QStringView","source"),"tokenize"),"10"))
    row, cut=init(at,"lineAt")["inner"][-1]["inner"]
    expect(init(row,"r"),("lines.at","n"))
    returned(cut,((("construct","QStringView","source"),"sliced"),"r.first",("-","r.end","r.first")))
    expect(init(initial,"input"),"source")
    test, body=detect["inner"]
    checked(test.get("opcode")=="||" and [x["value"] for x in walk(test)
            if x.get("kind")=="StringLiteral"]==['u"\x60\x60\x60"','u"~~~"'],"both marker families")
    maxima, backwards, context, opened, loop=body["inner"]
    size=("lines.size",)
    expect(init(maxima,"closers"),("+",size,"1"))
    start, _, cond, step, fill=backwards["inner"]
    expect(init(start,"i"),("-",("construct","int",size),"1"))
    expect(cond,(">=","i","0"))
    expect(step,("--","i"))
    copy, text, other, count, measure, choose, update=fill["inner"]
    here=("operator[]","closers","i")
    later=("operator[]","closers",("+","i","1"))
    expect(copy,("operator=",here,later))
    read=("operator()","lineAt","i")
    expect(init(text,"line"),((read,"trimmed"),))
    last=("line.back",)
    skip(other,("||",("line.isEmpty",),("&&",("operator!=",last,"96"),("operator!=",last,"126"))))
    expect(init(count,"length"),"1")
    back=("-",("-",("line.size",),"1"),"length")
    expect(measure["inner"][0],("&&",("<","length",("line.size",)),
           ("operator==",("operator[]","line",back),last)))
    expect(measure["inner"][1],("++","length"))
    expect(init(choose,"limit"),("if",("operator==",last,"96"),(here,"first"),(here,"second")))
    expect(update,("=","limit",("qMax","limit","length")))
    expect(init(context,"context"),("defaultValue","SourceFormat::InlineContext"))
    none=("-","1")
    expect(init(opened,"open"),none)
    start, _, cond, step, scan=loop["inner"]
    expect(init(start,"i"),"0")
    expect(cond,("<=","i",size))
    expect(step,("++","i"))
    parsed, state, protect, payload, close, opener, rewind=scan["inner"]
    eof=("construct","SourceFormat::InlineContext::Line",("fields","Prose","0","0"))
    expect(init(parsed,"parsed"),("if",("==","i",size),eof,("context.scan",read)))
    expect(init(state,"state"),"parsed.kind")
    idle=("<","open","0")
    expect(protect["inner"][0],("&&",("&&",("<","i",size),idle),("==","state","Prose")))
    skip(payload,("==","state","Payload"))
    guard, success=close["inner"]
    expect(guard,("==","state","Close"))
    visit, clear, done=success["inner"]
    start, _, cond, step, write=visit["inner"]
    expect(init(start,"j"),"open")
    expect(cond,("<=","j","i"))
    expect(step,("++","j"))
    expect(write,("=", (("operator[]","lines","j"),"opaque"),True))
    expect(clear,("=","open",none))
    checked(done["kind"]=="ContinueStmt","closed owner")
    guard, look=opener["inner"]
    expect(guard,("&&",idle,("==","state","Open")))
    save, marker, choice, pending=look["inner"]
    expect(save,("=","open","i"))
    expect(init(marker,"marker"),("context.delimiter",))
    expect(init(choice,"limit"),("if",(">","marker","0"),(later,"first"),(later,"second")))
    skip(pending,("<=",("qAbs","marker"),"limit"))
    guard, failure=rewind["inner"]
    expect(guard,(">=","open","0"))
    host, flag, mask, reset, resume=failure["inner"]
    expect(init(host,"line"),("operator[]","lines","open"))
    expect(flag,("=","line.broken",True))
    expect(mask,("fill",("+",("input.begin",),"line.first"),("+",("input.begin",),"line.end"),"32"))
    expect(reset,("operator=","context",("defaultValue","InlineContext")))
    expect(resume,("=","i",("exchange","open",none)))


def peer(m):
    token,fast,stale,lane,search,none=m["pairedLiteral"]
    expect(init(token,"token"),("read",("changed.text",)))
    expect(fast["inner"][0],"token.marker")
    capture,hit=fast["inner"][1]["inner"]
    expect(init(capture,"indexed"),("this.blockSummary.fencePeer","changed","token"))
    checked(early(hit,"indexed")==("indexed.isValid",),"only a real indexed match ends lookup")
    empty=("defaultValue","QTextBlock")
    checked(early(stale,empty)==("!",("this.blockSummary.current",("changed.document",))),"stale peer")
    expect(init(lane,"marker"),("if","token.marker","token.marker",("literalMarker",("changed.text",))))
    returned(none,empty)
    order=unique(x for x in walk(search) if x.get("kind")=="CXXStdInitializerListExpr")
    expect(unique(order["inner"]),("fields",True,False))
    other,reject,hosts,texts,create,read,header,*_=search["inner"][-1]["inner"]
    expect(init(other,"other"),("this.blockSummary.adjacentLiteral",("changed.blockNumber",),"before","marker"))
    skip(reject,("||",("!",("other.isValid",)),((("construct","QTextCursor","other"),"currentTable"),)))
    def bindings(n):
        return [(d["name"],expr(d["inner"][0])) for d in n["inner"]]
    checked(bindings(hosts)==[("first",("if","before","other","changed")),
                              ("last",("if","before","changed","other"))],"physical order")
    checked(bindings(texts)==[("start",("first.text",)), ("end",("last.text",))],"real endpoints")
    expect(init(create,"context"),("defaultValue","SourceFormat::InlineContext"))
    expect(init(read,"opening"),("context.scan","start"))
    expect(header["inner"][0],("==","opening.kind","Open"))
    branch,stop=header["inner"][1]["inner"]
    checked(early(branch,"other")==("&&","opening.prefix",("this.containerPair","first","last","context","end")),
            "container candidate must own its source interval")
    checked(stop["kind"]=="ContinueStmt","no invented payload after failed pairing")
    _,candidate,valid,middle,missing,tail,loop,done=m["containerPair"]
    expect(init(candidate,"candidate"),"context")
    checked(early(valid,False)==("!=", (("candidate.scan","ending"),"kind"),"Close"),"preflight")
    expect(init(middle,"between"),("this.betweenOwners","first","last"))
    checked(early(missing,False)==("!",("between.operator bool",)),"bound interval")
    expect(init(tail,"text"),(arrow("between","sliced"),"1"))
    skip_marker,raw,missing,joined,errors,ready=search["inner"][-1]["inner"][7:]
    skip(skip_marker,"marker")
    expect(init(raw,"between"),("this.betweenOwners","first","last"))
    skip(missing,("!",("between.operator bool",)))
    expect(init(joined,"source"),("operator+",("operator+","start",(arrow("between","toString"),)),"end"))
    expect(init(errors,"faults"),("damaged","source","default"))
    checked(early(ready,"other")==("||",("faults.isEmpty",),
            ("&&",(">=",(("faults.first",),"first"),("start.size",)),
            ("<=",(("faults.last",),"end"),("-",("source.size",),("end.size",))))),"both endpoints recovered")
    valid,extent,run,room,source,owners,current,slice_=m["betweenOwners"]
    none=("defaultValue","std::optional<QStringView>")
    checked(early(valid,none)==("||",("!",("this.bodyBasis.operator bool",)),
            ("!",("sameSnapshot",(arrow("this.bodyBasis","text"),),"this.markdown"))),"bound source")
    checked(bindings(extent)==[("left",("-",("+",("first.position",),("first.length",)),"1")),
                               ("right",("last.position",))],"seams")
    expect(init(run,"run"),("this.bodyBaseline.visible.runs.containing","left"))
    checked(early(room,none)==("||",("!","run.length"),("<",("+","run.start","run.length"),"right")),
            "uninterrupted grant")
    checked(bindings(source)==[(x,("+","run.original",("-",y,"run.start")))
              for x,y in (("start","left"),("stop","right"))],"source coordinates")
    checked(bindings(owners)==[(x,("this.bodyOwners.lineAt",y))
              for x,y in (("a","start"),("z","stop"))],"physical bindings")
    a=(arrow("a","raw"),"last")
    z=(arrow("z","raw"),"first")
    checked(early(current,none)==("||",("||",("||",("||",("||",
            ("!",("a.operator bool",)),("!",("z.operator bool",))),
            ("!=",(arrow("a","body"),"last"),"start")),
            ("!=",(arrow("z","body"),"first"),"stop")),(">=",a,z)),(">",z,("this.markdown.size",))),
            "owned and inside the source")
    returned(slice_,((("construct","QStringView","this.markdown"),"sliced"),a,("-",z,a)))
    expect(loop["inner"][0],("!",("text.isEmpty",)))
    locate,check,advance=loop["inner"][1]["inner"]
    expect(init(locate,"lf"),("text.indexOf","10","default","default"))
    checked(early(check,False)==("||",("<","lf","0"),("!=", (("context.scan",("text.first","lf")),"kind"),"Payload")),
            "every intervening physical row is literal in this same owner")
    expect(advance,("operator=","text",("text.sliced",("+","lf","1"))))
    returned(done,("==",(("context.scan","ending"),"kind"),"Close"))


def history(m):
    f=m["foldProjection"]
    expect(f[6],("=","closed",("&&","closed",("closedRun",
           ((arrow("this.doc","findBlockByNumber")),"start"),("-","stop","start")))))
    expect(f[7],("+=","nextCount",("-",("-","stop","start"),"count")))
    expect(f[19],("old.restore",("&","part")))
    expect(init(f[20],"expanded"),("capture",("&","part"),"0","prior.anchor","prior.position",
           ("part.blockCount",),"nextCount",("&&","closed",("closedRun",("part.begin",),("part.blockCount",)))))
    expect(f[23],("operator=","expanded.serialized","prior.serialized"))
    expect(f[-2],("operator=","prior",("move","expanded")))
    expect(f[-1],("=","prior.projectionWidth","count"))
    collect,case=m["capture"][3]["inner"]
    expect(collect,("&&",(">=","block","0"),("||","closed",("first.currentList",))))
    expect(case["inner"][1],("=","state.closed","closed"))
    transfer=unique(x for x in walk(m["step"][16]) if x.get("kind")=="LambdaExpr")
    b=transfer["inner"][-1]["inner"]
    test,inspect=b[1]["inner"]
    expect(test,("!",("target.items.isEmpty",)))
    checked(early(inspect["inner"][-1],False)==
            ("if","target.closed",("!",("closedRun","first","target.replaceCount")),
             ("||",("!",("first.textList",)),("!=",("extent","first",("last.position",)),"target.replaceCount"))),
             "a partial list requires surviving siblings")
    expect(b[2]["inner"][-1]["inner"][0],("=","inverse",("capture","this.doc","target.block",
           ("cursor.anchor",),("cursor.position",),"target.replaceCount","target.count","target.closed")))


def ranks(m):
    returned(unique(m["lane"]),("if","marker",("+","1",("construct","int",("<","marker","0"))),"0"))
    create,result=m["literalMarker"]
    expect(init(create,"context"),("defaultValue","SourceFormat::InlineContext"))
    returned(result,("if",("==",(("context.scan","text"),"kind"),"Open"),("context.delimiter",),"0"))
    test,record=m["read"][11]["inner"]
    expect(test,("sourceLine","b"))
    _,read,token,cell,tally,_=record["inner"]
    expect(init(read,"text"),("b.text",))
    expect(init(token,"token"),("read","text"))
    expect(init(cell,"cell"),("!=",((("construct","QTextCursor","b"),"currentTable"),),"nullptr"))
    expect(tally["inner"][0],("!","cell"))
    lane=("lane",("if","token.marker","token.marker",("literalMarker","text")))
    expect(tally["inner"][1],("=" ,("subscript","s.literalCount",lane),"1"))
    start,_,cond,step,add=m["operator+"][4]["inner"]
    expect(init(start,"i"),"0")
    expect(cond,("<","i","3"))
    expect(step,("++","i"))
    expect(add,("+=",("subscript","out.literalCount","i"),("subscript","b.literalCount","i")))
    _,index,ordinal,guard,answer=m["adjacentLiteral"]
    expect(init(index,"index"),("lane","marker"))
    after=("construct","int",("!","before"))
    partial=("query","this.tree","0",("+","row",after))
    expect(init(ordinal,"ordinal"),("+",("subscript",(partial,"literalCount"),"index"),after))
    expect(guard["inner"][0],("||",("<","ordinal","1"),
           (">","ordinal",("subscript",(("sum","this.tree"),"literalCount"),"index"))))
    find,call=strip(answer["inner"][0])["inner"]
    expect(find,arrow("this.doc","findBlockByNumber"))
    seek,fn=strip(call)["inner"]
    expect(seek,"this.lowerBound")
    returned(unique(strip(fn)["inner"][-1]["inner"]),(">=",("subscript","s.literalCount","index"),"ordinal"))


def extract_container_repair():
    peer(methods("editor/editor.h","Editor",{"containerPair":4,"pairedLiteral":1,"betweenOwners":2}))
    ranks({**methods("editor/blocksummary.h","Logical::Summary",{
             "lane":1,"literalMarker":1,"read":2,"operator+":1}),
           **methods("editor/blocksummary.h","Logical::BlockSummary",{"adjacentLiteral":3})})
    history({**methods("editor/undohistory.h","UndoHistory",{"foldProjection":4,"step":2}),
             **methods("editor/undohistory.h","UndoHistory::State",{"capture":7})})
    m=methods("document/markdownreader.cpp","Markdown::SourceLines",{"damaged":3})
    extract_matching(m["damaged"])
    return """From Corelib Require Import Lists.ListDef.
Require Import EditRender Rendering FenceProgram FenceLexer ContainerProgram ScopeNative.
Set Implicit Arguments.

(* Qt may strip additional Unicode space. Only the mandatory three
   units can occur after a genuine closer. All other decisions except
   the two marker units are left arbitrary, including false positives. *)
Definition trimUnit (unicode:nat->bool) c :=
  if orb (Nat.eqb c 96) (Nat.eqb c 126) then false else
  if orb (Nat.eqb c 13) (horizontal c) then true else unicode c.
Fixpoint rightTrim unicode (back:Text) :=
  match back with []=>[] | x::rest=>
    if trimUnit unicode x then rightTrim unicode rest else back end.
Fixpoint backwards (s:Text) :=
  match s with []=>[] | x::xs=>backwards xs++[x] end.
Definition trailing unicode wave s :=
  fst (markerTail (symbol wave) (rightTrim unicode (backwards s))).
Fixpoint boundAfter unicode wave (lines:list Text) :=
  match lines with []=>0 | x::xs=>
    Nat.max (trailing unicode wave x) (boundAfter unicode wave xs)
  end.
Fixpoint pendingClose ctx (lines:list Text) :=
  match lines with
  | []=>false
  | x::xs=>let o:=ContainerProgram.scan ctx x in
    match kind o with
    | Payload=>pendingClose (next o) xs
    | Close=>true
    | _=>false
    end
  end.
Definition fastClose unicode ctx lines :=
  match active ctx with
  | None=>false
  | Some m=>andb (Nat.leb (3+extra m) (boundAfter unicode (tilde m) lines))
                 (pendingClose ctx lines)
  end.
Fixpoint decideRows unicode ctx (lines:list Text) :=
  match lines with
  | []=>[]
  | x::xs=>let o:=ContainerProgram.scan ctx x in
    let out:=next o in
    match kind o with
    | Open=>if fastClose unicode out xs then row x Opening::decideRows unicode out xs
            else row x ErrorRow::decideRows unicode beginScope xs
    | Payload=>row x Code::decideRows unicode out xs
    | Close=>row x Closing::decideRows unicode out xs
    | Prose=>row x Body::decideRows unicode out xs
    end
  end.
Definition fenceUnit r cell structural unmatched bound :=
  match role r with
  | Opening | Code | Closing=>unitOf (original r) true cell structural unmatched bound
  | ErrorRow=>unitOf (original r) false cell true unmatched bound
  | Body=>unitOf (original r) false cell structural unmatched bound
  end.

(* For a bound source interval the LF walker visits exactly the intervening
   physical rows, after the preflight query on a copy of context. *)
Definition canEnd ctx text :=
  match kind (ContainerProgram.scan ctx text) with Close=>true | _=>false end.
Fixpoint crossGap ctx middle ending :=
  match middle with
  | []=>canEnd ctx ending
  | x::xs=>let r:=ContainerProgram.scan ctx x in
     match kind r with
     | Payload=>crossGap (next r) xs ending
     | _=>false
     end
  end.
Definition boundPair ctx middle ending :=
  andb (canEnd ctx ending) (crossGap ctx middle ending).
Definition folded (parsed current previous:bool) :=
  andb (andb parsed current) previous.
Definition collectItems closed listHead := orb closed listHead.
Definition listAllowed (items closed:bool) whole hasList sameExtent :=
  if items then if closed then whole else andb hasList sameExtent else true.

(* Zero is the non-fence rank. Positive and negative marker families
   occupy ranks one and two, independently of the width threshold. *)
Definition lane (value:option Marker) :=
  match value with None=>0 | Some m=>1+(if tilde m then 1 else 0) end.
Definition candidateLane s :=
  match readFence s with
  | Some m=>lane (Some m)
  | None=>let o:=ContainerProgram.scan beginScope s in
          match kind o with Open=>lane (active (next o)) | _=>0 end
  end.
Fixpoint tally index (items:list (option nat)) :=
  match items with []=>0 | None::xs=>tally index xs
    | Some slot::xs=>(if Nat.eqb slot index then 1 else 0)+tally index xs end.
Definition ordinal index earlier (before:bool) current :=
  if before then tally index earlier else tally index (earlier++[current])+1.
"""
