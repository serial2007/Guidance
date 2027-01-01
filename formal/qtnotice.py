"""Read Qt text slices, preserved intervals and the planned delivery gate.

A block observation contains its UTF-16 payload and trailing native unit.
The final unit belongs to Qt, never to an editable grant. The projection
uses offsets relative to the current block after findBlock and next.
"""
if __package__:
    from .frames import methods, expect, returned, early, init, arrow
    from .viewport import expr, checked, editor_declaration, unique, walk, lower
else:
    from frames import methods, expect, returned, early, init, arrow
    from viewport import expr, checked, editor_declaration, unique, walk, lower


def slices(m):
    para,line,frame,keep=m["textUnit2"]
    checks={("operator==","ch","ParagraphSeparator"):"(Nat.eqb c paragraph)",
            ("==","space","PlainClipboard"):"clipboard",
            ("operator==","ch","LineSeparator"):"(Nat.eqb c soft)",
            ("!=","space","Content"):"visible",
            ("operator==","ch",("construct","QChar","64976")):"(Nat.eqb c 64976)",
            ("operator==","ch",("construct","QChar","64977")):"(Nat.eqb c 64977)"}
    tests=[lower(early(n,"10"),checks) for n in (para,line,frame)]
    returned(keep,"ch")
    normalize,send=m["textUnits2"]
    mode,replace,loop=normalize["inner"]
    expect(mode,("==","space","Content"))
    expect(replace,("value.replace","ParagraphSeparator",("textUnit","ParagraphSeparator","default"),"default"))
    expect(loop["inner"][-1],("operator=","ch",("textUnit","ch","space")))
    returned(send,"value")
    returned(unique(m["captureUnits2"]),("textUnits",("doc.toRawText",),"space"))
    start,reject,reserve,end,scan,answer=m["captureUnits3"]
    expect(init(start,"value"),("defaultValue","QString"))
    bad=lower(early(reject,"value"),{"doc":"attached",("<","at","0"):"negative",
        ("<=","count","0"):"(Nat.eqb count 0)",
        (">","count",("-",("-",("doc.characterCount",),"1"),"at")):"(Nat.ltb size (at_+count))"})
    expect(reserve,("value.reserve","count"))
    expect(init(end,"end"),("+","at","count"))
    locate,_,more,next_,body=scan["inner"]
    expect(init(locate,"b"),("doc.findBlock","at"))
    expect(more,("&&",("b.isValid",),("<","at","end")))
    expect(next_,("operator=","b",("b.next",)))
    boundary,stop,inside,sep=body["inner"]
    expect(init(boundary,"boundary"),("-",("+",("b.position",),("b.length",)),"1"))
    expect(init(stop,"stop"),("qMin","boundary","end"))
    expect(inside["inner"][0],("<","at","stop"))
    choose,bulk,small=unique(inside["inner"][1]["inner"])["inner"]
    fast=lower(expr(choose),{(">=",("-","stop","at"),("/",("b.length",),"2")):
         "(Nat.leb (Nat.div (S (length chars)) 2) n)"})
    data,put,finish=bulk["inner"]
    expect(init(data,"text"),("b.text",))
    expect(put,("operator+=","value",((("construct","QStringView","text"),"sliced"),
             ("-","at",("b.position",)),("-","stop","at"))))
    expect(finish,("=","at","stop"))
    test,append=unique(small["inner"])["inner"]
    expect(test,("<","at","stop"))
    expect(append,("operator+=","value",("doc.characterAt",("++","at"))))
    expect(sep["inner"][0],("<","at","end"))
    expect(sep["inner"][1],("operator+=","value",("doc.characterAt",("++","at"))))
    for read in [append,sep]:
        checked(unique(n for n in walk(read) if n.get("opcode")=="++")["isPostfix"],
                "read before advancing")
    returned(answer,("textUnits",("move","value"),"Content"))
    first,whole,part=m["captureSelection1"]
    expect(init(first,"first"),("cursor.selectionStart",))
    all_=lower(early(whole,("captureUnits",("cursor.document",),"default")),{
        "first":"(negb (Nat.eqb first 0))",("cursor.hasSelection",):"selected_",
        ("==",("cursor.selectionEnd",),("-",((("cursor.document",),"characterCount"),),"1")):
           "(Nat.eqb last size)"})
    returned(part,("captureUnits",("cursor.document",),"first",("-",("cursor.selectionEnd",),"first")))
    return f"""
Definition normalize paragraph soft (visible clipboard:bool) c :=
 if {tests[0]} then LF else if {tests[1]} then LF else if {tests[2]} then LF else c.
Definition unitAt paragraph := normalize paragraph 0 false false.
Definition badSlice (attached negative:bool) size at_ count := {bad}.
Definition allSelected first last size (selected_:bool) := {all_}.
Fixpoint readChars n (chars:Text) :=
 match n,chars with S k,c::more=>c::readChars k more | _,_=>[] end.
Definition chunk (chars:Text) pos n :=
 if {fast} then selected chars pos n else readChars n (skipn pos chars).
Definition Row := (Text*nat)%type.
Fixpoint wire (bs:list Row) : Text :=
 match bs with []=>[] | (chars,edge)::rest=>chars++edge::wire rest end.
Fixpoint walkRows (bs:list Row) at_ count : Text :=
 match bs with
 | []=>[]
 | (chars,edge)::rest=>
   if Nat.ltb (length chars) at_ then
     walkRows rest (at_-S (length chars)) count
   else let n:=Nat.min (length chars-at_) count in
        let front:=chunk chars at_ n in
        match count-n with
        | 0=>front
        | S k=>front++edge::walkRows rest 0 k end
 end.
Definition boundedRead paragraph bs pos count :=
 if badSlice true false (length (wire bs)-1) pos count then []
 else map (unitAt paragraph) (walkRows bs pos count).
Definition wholeRead paragraph bs :=
 map (unitAt paragraph) (firstn (length (wire bs)-1) (wire bs)).
"""


def guard_program(r,history,state,origin):
    start,end,gate,local,pick,gap,check,answer=r['retained']
    expect(init(start,"left"),("-","c.before","pos"))
    expect(init(end,"right"),("-",("-","removed","left"),"c.removed"))
    # Project negative differences as tests on the operands BEFORE
    # natural subtraction. Both receipt coordinates are the same in record.
    guard=lower(early(gate,False),{
      ("<","left","0"):"(Nat.ltb (position c) pos)",
      ("<","right","0"):"(Nat.ltb take (l+removed c))",
      ("!=",("-",("-","added","left"),"c.added"),"right"):"(negb (Nat.eqb put (l+added c+r)))",
      ("same","pos","pos","left"):"(same pos pos l)",
      ("same",("+","c.before","c.removed"),("+","c.after","c.added"),"right"):
        "(same (position c+removed c) (position c+added c) r)"})
    checked(early(local,True)==("!",("split.operator bool",)),"no composition hole")
    expect(init(pick,"p"),("operator*","split"))
    expect(init(gap,"kept"),("-",("-","c.removed",("p.deleted",)),("p.erased",)))
    bad=lower(early(check,False),{("<","kept","0"):"(Nat.ltb (removed c) (deleted p+erased p))",
                                 (">","kept","c.added"):"(Nat.ltb (added c) kept)"})
    op,side,forward,reverse=expr(unique(answer["inner"]))
    checked((op,side)==("if",("<",("p.start",),("p.target",))),"selection before relative replacement")
    def compare(x):
        if isinstance(x,str):
            return {"kept":"kept","c.added":"(added c)"}[x]
        key,*args=x
        if key=="same": return "same "+" ".join(map(compare,args))
        if key in ("+","-"):return "("+compare(args[0])+key+compare(args[1])+")"
        checked(not args and key in {"p.start","p.target","p.deleted","p.erased"},"IME coordinate")
        return "("+key[2:]+" p)"
    mirror,source=history["previousInput"]
    checked(early(mirror,("captureUnits",("this.mirror.get",),"at","count"))==
            ("this.mirror.operator bool",),"read old Qt mirror")
    returned(source,("base.runs.materialize","base.text","at","count"))
    items=history["recordInput"]
    expect(init(items[0],"delivery"),("exchange","this.issuedInput","nullptr"))
    expect(init(items[2],"runs"),"base.runs")
    expect(init(items[3],"authored"),("this.acceptsInput",))
    count=("-", (arrow("this.doc","characterCount"),), "1")
    *args,take,previous,extra=init(items[7],"receipt")["inner"]
    expect(extra,"extra")
    checked(tuple(map(expr,args))==("range.recordNotification","base",count,"pos","removed","added"),
            "drive ordinary path from notification")
    returned(unique(take["inner"][-1]["inner"]),("captureUnits",("this.doc.operator QTextDocument *",),"at","count"))
    returned(unique(previous["inner"][-1]["inner"]),("this.previousInput","base","at","count"))
    delivery=lower(expr(items[8]["inner"][0]),{
        "delivery":"offered",("receipt.operator bool",):"received","authored":"authored",("extra.isEmpty",):"isolated",
        ("==","delivery.destination",("&","base")):"owner",
        ("operator==",("delivery.prior.epoch.lock",),"this.inputEpoch"):"epoch",
        ("delivery.plan.acknowledges",count,"pos","removed","added"):"shape",
        ("delivery.matches","runs","base.runs",("operator*","receipt")):"matches"})
    expected,reject,value,success=state["matches"]
    expect(init(expected,"expected"),("this.plan.change",))
    tests={("before.sameRoot","this.prior.runs"):"shared",
           ("!=",("observed.covered",),("this.candidate.covered",)):"(negb (Nat.eqb observed candidate))"}
    for field,name in (("before","position"),("after","position"),("removed","removed"),("added","added")):
        tests[("!=","actual."+field,"expected."+field)]=f"(negb (Nat.eqb ({name} actual) ({name} expected)))"
    refuse=lower(early(reject,False),tests)
    expect(init(value,"payload"),("observed.text","actual.after","actual.added"))
    returned(success,("&&",("payload.operator bool",),
        ("operator==",("this.candidate.text","actual.after","actual.added"),"payload")))
    shared=lower(expr(unique(unique(origin["sameRoot"])["inner"])),{
        ("operator==","this.root.node","other.root.node"):"node",
        ("==","this.root.shift","other.root.shift"):"shift",
        ("==","this.editedEnd","other.editedEnd"):"terminal",
        ("operator==","this.endWriting","other.endWriting"):"note"})
    return collateral(r,items)+f"""
Definition sameRoot (node shift terminal note:bool) := {shared}.
Definition equalSlice (old now:nat->nat->Text) a b n :=
 if Nat.eqb n 0 then true else
 let value:=now b n in
 if Nat.eqb (length value) n then if sameText (old a n) value then true else false else false.
Definition retained (same:nat->nat->nat->bool) c pos take put split :=
 let l:=position c-pos in let r:=take-l-removed c in
 if {guard} then false else
 match split with
 | None=>true
 | Some p=>
   let kept:=removed c-deleted p-erased p in
   if {bad} then false else if Nat.ltb (start p) (target p)
   then {compare(forward)} else {compare(reverse)} end.
Definition payloadEqual (observed candidate:option Text) :=
 match observed,candidate with
 | Some x,Some y=>if sameText x y then true else false
 | _,_=>false end.
Definition matchesPlan (shared:bool) actual expected observed candidate payload prepared :=
 if {refuse} then false else payloadEqual payload prepared.
Definition acceptDraft (offered received authored isolated owner epoch shape matches:bool) :=
 {delivery}.
"""


def extract_slices():
    parts={}
    for name,k in (("captureUnits",3),("captureUnits",2),("textUnit",2),("textUnits",2),("captureSelection",1)):
        root=editor_declaration("textunits.h","EditHistory::"+name,"FunctionDecl",name,definition=True,arity=k)
        parts[name+str(k)]=root["inner"][-1]["inner"]
    return "From Corelib Require Import Lists.ListDef.\nRequire Import EditRender.\n"+slices(parts)


def extract_guards():
    r=methods("document/edit.h","SourceEdit::InputRange",{"retained":6,"changedRuns":4,"recordNotification":8})
    h=methods("editor/undohistory.h","UndoHistory",{"recordInput":5,"previousInput":3})
    state=methods("editor/undohistory.h","UndoHistory::ProjectionInput",{"matches":3})
    o=methods("document/sourceformat.h","SourceFormat::OriginRuns",{"sameRoot":1})
    return header+guard_program(r,h,state,o)

header="""From Corelib Require Import Lists.ListDef.
Require Import EditRender IndexedRows PlanProgram IMEProgram.
"""


def collateral(r,items):
    observe=init(r["recordNotification"][4],"observe")["inner"][-1]["inner"]
    empty,old,read,fail,scan,ok=observe
    checked(early(empty,True)==("!","count"),"empty edge")
    expect(init(old,"prior"),("previous","oldAt","count"))
    expect(init(read,"current"),("capture","newAt","count"))
    reject=lower(early(fail,False),{"prior":"available",
        ("!=",("prior.size",),"count"):"(negb (Nat.eqb (length prior) count))",
        ("!=",("current.size",),"count"):"(negb (Nat.eqb (length current) count))"})
    checked(tuple(map(expr,scan["inner"][:-1]))==
       ("changedRuns",("operator*","prior"),"current","newAt"),"observe stable offsets")
    size,store,note=scan["inner"][-1]["inner"][-1]["inner"]
    expect(init(size,"n"),("construct","int",("value.size",)))
    expect(store,("draft.runs.replace","at","n",("value.toString",)))
    expect(note,("extra.append",("fields","at","n","at","n")))
    returned(ok,True)
    _,initI,loop=r["changedRuns"]
    expect(init(initI,"i"),"0")
    expect(loop["inner"][0],("<","i",("current.size",)))
    keep,start,run,emit=loop["inner"][1]["inner"]
    a,b=("prior.at","i"),("current.at","i")
    keepTest=lower(expr(keep["inner"][0]),{("operator==",a,b):"(Nat.eqb x y)"})
    inc,advance=keep["inner"][1]["inner"]
    expect(inc,("++","i"))
    checked(advance["kind"]=="ContinueStmt","do not replace equal units")
    expect(init(start,"first"),("++","i"))
    checked(init(start,"first").get("isPostfix"),"run begins before advancing")
    expect(run["inner"][0],("&&",("<","i",("current.size",)),("operator!=",a,b)))
    expect(run["inner"][1],("++","i"))
    expect(emit,("issue",("+","at","first"),("current.sliced","first",("-","i","first"))))
    save,_,_,extra=items[9]["inner"][1]["inner"]
    expect(save,("operator=","this.beforeInput",("fields","this.inputEpoch","runs","receipt",
            ("defaultValue","std::optional<InputBasis>"),"extra")))
    expect(extra["inner"][0],("this.inputRecorded.operator bool",))
    expect(extra["inner"][1]["inner"][1]["inner"][0]["inner"][-1],"extra")
    expect(extra["inner"][1]["inner"][-1],("operator()","this.inputRecorded","item"))
    return f"""
Definition unavailable (available:bool) (prior current:Text) count := {reject}.
(* A maximal interval of different code units becomes one replacement.
   Stable cells retain their original positions and associated metadata. *)
Inductive Segment := Keep (x:nat) | Replace (payload:Text).
Definition extend y spans :=
 match spans with Replace ys::more=>Replace (y::ys)::more | _=>Replace [y]::spans end.
Fixpoint changes (prior current:Text) : list Segment :=
 match prior,current with
 | x::xs,y::ys=>let rest:=changes xs ys in
   if {keepTest} then Keep x::rest else extend y rest
 | _,_=>[] end.
"""
