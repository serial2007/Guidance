"""Translate the authored label transducer and the temporary fence row protocol.

History stores UTF-16 positions. None encodes -1, not position zero.
The caller observes mutable Qt values again after each view-only change.
"""
import json

if __package__:
    from .frames import methods, init, expect, early, returned
    from .viewport import expr, lower, strip, unique, walk, checked, editor_declaration
else:
    from frames import methods, init, expect, early, returned
    from viewport import expr, lower, strip, unique, walk, checked, editor_declaration


def check_label_paths(literal,span,link_target):
    checked(early(literal[0],("encode","text"))=="label","quote raw labels before ordinary escapes")
    expect(init(span[16],"htmlOnly"),("f.isAnchor",))
    expect(init(span[19],"payload"),("if",("combined.isNull",),("frag.text",),"combined"))
    test,branch=span[20]["inner"]
    expect(test,"htmlOnly")
    body=branch["inner"]
    expect(init(body[0],"text"),("encode","payload"))
    returned(body[-1],"tag")
    checked([n["referencedDecl"]["name"] for n in walk(body[4])
             if n.get("referencedDecl",{}).get("kind") in ("VarDecl","ParmVarDecl")]==["tag","css","text"],
             "use the encoded text inside the anchor")
    # Attribute quoting must precede insertion of any generated references.
    for call,field,tokens in zip(link_target[:2],["path","title"],
                                 [[38,'"&amp;"',92,'"&#92;"'],[38,'"&amp;"']],strict=True):
        checked([x["value"] for x in walk(call) if x.get("kind") in ("CharacterLiteral","StringLiteral")]==tokens,
                "escape literal entities in "+field)
        checked([x["referencedDecl"]["name"] for x in walk(call)
                 if x.get("referencedDecl",{}).get("kind")=="ParmVarDecl"]==[field],"attribute destination")


def label_paths():
    def read(file,ns,name):
        decl=editor_declaration("../document/"+file,ns+name,"FunctionDecl",name,definition=True)
        return decl["inner"][-1]["inner"]
    def writer(name):
        return read("markdownwriter.cpp","Markdown::(anonymous namespace)::",name)
    check_label_paths(writer("literal"),read("markdown.h","Markdown::","spanContent"),writer("linkTarget"))


def label_program(m):
    out,reserve,loop,result=m["encode"]
    expect(init(out,"out"),("defaultValue","QString"))
    expect(reserve,("out.reserve",("value.size",)))
    checked(loop["kind"]=="CXXForRangeStmt","one pass over UTF-16")
    _,source,_,_,_,_,unit,body=loop["inner"]
    expect(source["inner"][0]["inner"][-1],"value")
    expect(init(unit,"ch"),("*",loop["inner"][2]["inner"][0]["name"]))
    returned(result,"out")
    branch=unique(body["inner"])
    cases=[]
    while branch["kind"]=="IfStmt":
        test,emit,branch=branch["inner"]
        op,var,key=expr(test)
        checked((op,var)==("operator==","ch") and key.isdecimal(),"unit comparison")
        call,dst,literal=strip(emit)["inner"]
        expect(call,"operator+=")
        expect(dst,"out")
        quoted=strip(literal)
        checked(quoted["kind"]=="StringLiteral","constant emitted token")
        wire="::".join(str(b) for b in json.loads(quoted["value"]).encode("ascii"))
        cases.append(f" if Nat.eqb c {key} then {wire}::[] else")
    expect(branch,("operator+=","out","ch"))
    return """Definition labelUnit (c:nat) : Text :=
"""+"\n".join(cases)+"""
 [c].
Fixpoint writeLabel (s:Text) : Text :=
 match s with []=>[] | c::t=>labelUnit c++writeLabel t end.
"""


def stop_program(m):
    setting,split=m["noteStop"]
    expect(setting,("=","this.activeStop",("if","insert","at",("-","1"))))
    expect(split,("=","this.newCommand",True))
    returned(unique(m["currentStop"]),"this.activeStop")
    direction,take=m["requiredStop"]
    expect(init(direction,"from"),("if","redo","this.future","this.past"))
    returned(take,("if",("from.isEmpty",),"this.activeStop",(("from.constLast",),"requiredStop")))
    returned(unique(m["suspend"]),("fields",("this.snapshot",),"this.serialized","this.activeStop"))
    expect(m["resumeInput"][0],("=","this.activeStop","value.stop"))
    expect(m["resumeInput"][1],("operator=","this.serialized",("move","value.endpoint")))
    record=m["record"][21]["inner"]
    expect(record[0],("&&",("!","this.automatic"),("!","this.projecting")))
    save=record[1]["inner"][0]["inner"][1]["inner"]
    expect(save[3],("=", (("this.past.last",),"restoredStop"),("exchange","this.activeStop",("-","1"))))
    for op,key in zip(m["foldProjection"][-6:-4],["restoredStop","requiredStop"],strict=True):
        expect(op,("=","expanded."+key,"prior."+key))
    step=m["step"]
    guard=early(step[3],False)
    checked(guard[0]=="||" and guard[2]==("!=", (("from.constLast",),"requiredStop"),"this.activeStop"),
            "test required topology before transfer")
    emit=unique(x for x in walk(step[16]) if x.get("kind")=="LambdaExpr")["inner"][-1]["inner"]
    assigns={}
    fields={"target.restoredStop":"(restoreSide pair)","target.requiredStop":"(requireSide pair)"}
    for stmt in emit[-10:-8]:
        op,dst,src=expr(stmt)
        checked(op=="=" and src in fields,"history inverse")
        assigns[dst]=fields[src]
    expect(step[25],("=","this.activeStop","state.restoredStop"))
    desired,same,release,failed,none,edge,invalid,attach,ok=m["prepareReplayStop"]
    expect(init(desired,"desired"),("this.page.history.requiredStop","redo"))
    current=("this.page.history.currentStop",)
    checked(early(same,True)==("==",current,"desired"),"equal stops")
    expect(release["inner"][0],(">=",current,"0"))
    expect(release["inner"][1],("this.releaseCodeStop",True))
    checked(early(failed,False)==(">=",current,"0"),"must finish removal")
    checked(early(none,True)==("<","desired","0"),"unprojected destination")
    expect(init(edge,"edge"),((("this.page.document",),"findBlock"),"desired"))
    denied=lower(early(invalid,False),{("edge.isValid",):"valid",
        ("!=",("-",("+",("edge.position",),("edge.length",)),"1"),"desired"):"(negb atEnd)",
        ("code","edge"):"code"})
    expect(attach,("this.projectCodeStop","edge"))
    returned(ok,("==",current,"desired"))
    return f"""Definition StopPosition:=option nat.
Record Stops:=stops {{requireSide:StopPosition; restoreSide:StopPosition}}.
Definition remember at_ (insert:bool) := if insert then Some at_ else @None nat.
Definition captureStop (active:StopPosition) := (stops None active,@None nat).
Definition invertStops pair := stops {assigns['inverse.requiredStop']} {assigns['inverse.restoredStop']}.
Definition sameStop (a b:StopPosition) :=
 match a,b with None,None=>true | Some i,Some j=>Nat.eqb i j | _,_=>false end.
Definition reconcileStop current desired (release: nat->StopPosition)
 (read:nat->bool*bool*bool) (attach:nat->StopPosition) :=
 if sameStop current desired then (true,current) else
 let next:=match current with None=>None | Some n=>release n end in
 match next with
 | Some _=>(false,next)
 | None=>match desired with
   | None=>(true,next)
   | Some n=>let '(valid,atEnd,code):=read n in
     if {denied} then (false,next) else
     let observed:=attach n in (sameStop observed desired,observed)
   end
 end.
Definition transferStop current pair :=
 if sameStop current (requireSide pair) then Some (restoreSide pair,invertStops pair) else None.
"""


def boundary_program(m):
    opening=m["typeDelimiter"][33]["inner"][1]["inner"][-2]
    spent=lower(expr(opening["inner"][0]),{"block":"inFence"})
    expect(m["changeBlockStyle"][1]["inner"][0],("insertion.operator bool",))
    expect(m["changeBlockStyle"][1]["inner"][1],("this.page.history.markSerialized",("version","this.committed")))
    front,action=m["leaveCode"][9]["inner"]
    projected=lower(expr(front),{"before":"before","table":"table",("outside.isValid",):"valid",
        "sameContainer":"same",("horizontalRule","outside"):"rule",("this.openCodeStop.operator bool",):"callback"})
    finish,call,done=action["inner"]
    expect(finish["inner"][0],"removeEmptyLast")
    expect(finish["inner"][1],("transaction.endEditBlock",))
    expect(call,("operator()","this.openCodeStop","edge"))
    returned(done,None)
    last=m["writeAtStop"][10]["inner"][2]["inner"][1]["inner"][3]["inner"][1]["inner"]
    initAt,start,loop,extra=last
    expect(initAt,("=","at",("construct","int",("this.markdown.size",))))
    expect(init(start,"i"),"at")
    expect(loop["inner"][0],("&&",("&&","feeds","i"),
                               ("operator==",("this.markdown.at",("-","i","1")),"10")))
    checked([expr(x) for x in loop["inner"][1]["inner"]]==[("--","i"),("--","feeds")],"scan old tail")
    expect(extra["inner"][0],("&&","i",("operator==",("this.markdown.at",("-","i","1")),"10")))
    reject,emit=extra["inner"][1]["inner"]
    refuse=lower(early(reject,("defaultValue","std::optional<Written>")),{
        ("!=",("this.bodyOwners.terminal",),"at"):"(negb terminal)",
        ("!=","stop",("base.runs.covered",)):"(negb complete)",
        ("<=","g.length",("-",("last.blockNumber",),("first.blockNumber",))):"(Nat.leb units breaks)"})
    returned(emit,("construct","Written",("fields","g.before","0","g.length",("-","at","1"),"at",
         ("writeBlocks","first","last","this.page.pureMarkdown","default"),*("fieldDefault",)*4,("defaultValue","std::shared_ptr<const Boundary>"))))
    scan=m["blankSite"][-5]["inner"]
    expect(init(scan[0],"p"),"low")
    expect(scan[2],("<","p","high"))
    expect(scan[3],("++","p"))
    lf,deny,end,right,stop=scan[-1]["inner"]
    expect(lf["inner"][0],("operator==",("raw.at","p"),"10"))
    checked((lf["inner"][1]["kind"],stop["kind"])==("ContinueStmt","BreakStmt"),"first non-LF")
    bad=lower(early(deny,("defaultValue","std::optional<BlockSite>")),{
        ("<",("-","p","low"),"left"):"(Nat.ltb distance left)",
        ("this.references.hasPayload","p"):"hasPayload",("==",("this.references.skip","p"),"p"):"unskipped"})
    expect(end,("=","high","p"))
    expect(right,("=","right","2"))
    return f"""Definition spentAfter (inFence:bool):={spent}.
Definition useProjection (before table valid same rule callback:bool):={projected}.
Definition replaceTerminal (terminal complete:bool) units breaks at_ :=
 if {refuse} then None else Some (at_-1,at_).
Definition beforeHidden distance left (hasPayload unskipped:bool) :=
 if {bad} then None else Some (distance,2).
"""


def authoring(m):
    return ("From Corelib Require Import Lists.ListDef.\nRequire Import EditRender.\n"+
            label_program(m)+stop_program(m)+boundary_program(m))


def extract_authoring():
    label_paths()
    m=methods("document/linktext.h","Markdown::LinkText",{"encode":1})
    m.update(methods("editor/undohistory.h","UndoHistory",{
        "step":2,"record":3,"resumeInput":2,"suspend":0,"currentStop":0,
        "noteStop":2,"requiredStop":1,"foldProjection":4}))
    m.update(methods("editor/editor.h","Editor",{"prepareReplayStop":1,
        "writeAtStop":2,"changeBlockStyle":4,"typeDelimiter":1}))
    m.update(methods("editor/bodyowners.h","Logical::BodyOwners",{"blankSite":3}))
    m.update(methods("editor/writingpage.h","WritingPage",{"leaveCode":3}))
    return authoring(m)


def readable_label(plain,link):
    wrap,deny,drop,empty,scan,yes=plain
    expect(init(wrap,"wrapped"),("&&",("value.startsWith","91"),("value.endsWith","93")))
    context=lower(early(deny,False),{"wrapped":"wrapped","independent":"independent"})
    expect(drop["inner"][0],"wrapped")
    expect(drop["inner"][1],("operator=","value",("value.sliced","1",("-",("value.size",),"2"))))
    checked(early(empty,False)==("value.isEmpty",),"nonempty core")
    begin,_,bound,inc,body=scan["inner"]
    expect(init(begin,"i"),"0")
    expect(bound,("<","i",("value.size",)))
    expect(inc,("++","i"))
    unit,word,number,bad=body["inner"]
    expect(init(unit,"ch"),("value.at","i"))
    for case in (word,number):
        checked(case["inner"][1]["kind"]=="ContinueStmt","advance by one")
    basic=lower(expr(word["inner"][0]),{("ch.isLetterOrNumber",):"(word c)",
                                       ("operator==","ch","32"):"(Nat.eqb c 32)"})
    numeric=lower(expr(number["inner"][0]),{("operator==","ch","126"):"(Nat.eqb c 126)",
         (">","i","0"):"(present prev)",("<",("+","i","1"),("value.size",)):"(present next)",
         ((("value.at",("-","i","1")),"isDigit"),):"(decimalAt digit prev)",
         ((("value.at",("+","i","1")),"isDigit"),):"(decimalAt digit next)"})
    returned(bad,False)
    returned(yes,True)
    guard,take,other=link[1]["inner"]
    row=("this.runs.first",)
    chosen=lower(expr(guard),{("this.href.isEmpty",):"emptyTarget",("this.label.isEmpty",):"emptyLabel",
        ("this.styled.isEmpty",):"emptyStyle",("==",("this.runs.size",),"1"):"one",
        (row,"style"):"marks",(row,"quoted"):"quoted",
        ("plain",(row,"text"),"this.independent"):"plain"})
    copy,clear=take["inner"]
    expect(copy,("operator=","this.label",("move",(row,"text"))))
    expect(clear,("this.runs.clear",))
    expect(unique(other["inner"]),("this.flush",))
    return f"""From Corelib Require Import Lists.ListDef.
Require Import EditRender.
Definition present (x:option nat) := match x with None=>false|_=>true end.
Definition decimalAt (digit:nat->bool) x := match x with None=>false |Some u=>digit u end.
Definition keepUnit (word digit:nat->bool) prev c next :=
 orb {basic} {numeric}.
Fixpoint readable word digit prev (s:Text) :=
 match s with []=>true | c::rest=>
   let next:=match rest with []=>None|u::_=>Some u end in
   andb (keepUnit word digit prev c next) (readable word digit (Some c) rest) end.
Definition plainLabel word digit (independent wrapped:bool) (core:Text) :=
 if {context} then false else
 match core with []=>false|_=>readable word digit None core end.
Definition usePlain (emptyTarget emptyLabel emptyStyle one marks quoted plain:bool) := {chosen}.
"""


def extract_readable_label():
    plain=methods("document/linktext.h","Markdown::LinkText",{"plain":2})
    writer=methods("document/markdownwriter.cpp","Markdown::(anonymous namespace)::InlineWriter",{"link":2})
    return readable_label(plain["plain"],writer["link"])
