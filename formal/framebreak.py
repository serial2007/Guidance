"""Translate structural paragraph deletion and the seam write it authorizes."""
if __package__:
    from .frames import methods, init, expect, early, returned, arrow
    from .viewport import editor_declaration, lower, unique, expr, checked, walk
else:
    from frames import methods, init, expect, early, returned, arrow
    from viewport import editor_declaration, lower, unique, expr, checked, walk


def blank_dispatch(page,end):
    s=page["eraseBlankBoundary"]
    checked(early(s[0],False)==("||",("||",("this.isReadOnly",),("c.hasSelection",)),("c.currentTable",)),"unselected root boundary")
    checked(early(s[1],True)==("this.eraseAdjacentRule","c","back"),"rule before blank")
    s=s[:1]+s[2:]
    expect(init(s[1],"block"),("c.block",))
    expect(init(s[2],"previous"),("block.previous",))
    plain=lower(expr(unique(unique(init(s[3],"empty")["inner"][-1]["inner"])["inner"])),
        {("b.isValid",):"valid",("==",("b.length",),"1"):"empty",
         ("bodyLine","b"):"body",("sourceLine","b"):"literal"})
    a,left,rest=s[8]["inner"]
    b,right,pass_=rest["inner"]
    expect(left,("=","at",("previous.position",)))
    expect(right,("=","at",("block.position",)))
    terms={"back":"back",("c.atBlockStart",):"atStart",("operator()","empty","previous"):"priorBlank",
           ("operator()","empty","block"):"blank","protectedLeft":"guarded",
           "afterFrame":"afterFrame","beforeFrame":"beforeFrame"}
    prev=lower(expr(a),terms)
    here=lower(expr(b),terms)
    protect=lower(early(pass_,True),terms)
    checked(early(s[9],False)==("<","at","0"),"no negative cut")
    guard=lower(early(s[10],("||","beforeFrame","protectedLeft")),{
        (">=","at",("-",((("this.document",),"characterCount"),),"1")):"(Nat.leb size at_)",
        ("operator!=",((("this.document",),"characterAt"),"at"),"ParagraphSeparator"):"(negb separator)"})
    expect(s[11],("c.setPosition","at","default"))
    expect(s[12],("c.setPosition",("+","at","1"),"KeepAnchor"))
    expect(s[13],("this.eraseAndLayout","c"))
    returned(s[-1],True)
    last,test,other=end
    expect(init(last,"last"),("doc.lastBlock",))
    table=lower(early(test,"Table"),{
        ("==",("last.length",),"1"):"empty",("==",("blockKind","last"),"Body"):"body",
        ((("last.previous",),"isValid"),):"valid",
        ((("construct","QTextCursor",("last.previous",)),"currentTable"),):"frame"})
    returned(other,("blockKind","last"))
    return f"""
Definition isBlank (valid empty body literal:bool) := {plain}.
Definition tailFrame (empty body valid frame:bool) := {table}.
Inductive BreakAction := Pass | Hold | Erase (first stop:nat).
Definition cutBlank size at_ (separator beforeFrame guarded:bool) :=
 if {guard} then (if orb beforeFrame guarded then Hold else Pass)
 else Erase at_ (at_+1).
Definition dispatchBlank size left right (back atStart priorBlank blank guarded afterFrame beforeFrame:bool)
                        (isSeparator:nat->bool) :=
 if {prev} then cutBlank size left (isSeparator left) beforeFrame guarded else
 if {here} then cutBlank size right (isSeparator right) beforeFrame guarded else
 if {protect} then Hold else Pass.
"""


def separator_program(editor):
    s=editor["writeBreaks"]
    proposal,valid,done=s[0]["inner"]
    expect(init(proposal,"rules"),("this.writeRules","g","first"))
    expect(valid,("rules.operator bool",))
    returned(done,"rules")
    s=s[1:]
    test,send=editor["describeBodyInput"][12]["inner"]
    expect(test,("!",("writing.operator bool",)))
    expect(send,("operator=","writing",("this.writeBreaks",("operator*","gap"),"first")))
    none=("defaultValue","std::optional<Written>")
    expect(init(s[1],"base"),"this.bodyBaseline.visible")
    expect(init(s[2],"from"),("+","g.before","g.removed"))
    checked(early(s[3],none)==("||",(">","from",("base.text.size",)),
            ("!=",("base.original",("-","g.start","1")),("-","g.before","1"))),"old boundary")
    loop=s[4]["inner"]
    expect(init(loop[0],"i"),"g.before")
    expect(loop[2],("<","i","from"))
    expect(loop[3],("++","i"))
    checked(early(loop[4],none)==("operator!=",("base.text.at","i"),"10"),"breaks only")
    checked(early(s[7],none)==("!=",("+",("frame.lastPosition",),"1"),"g.start"),"first position after frame")
    expect(init(s[8],"at"),("this.bodyOwners.frameEnd",
           ("base.original",("-",("frame.firstPosition",),"1")),("*","frame")))
    expect(init(s[10],"end"),"at")
    expect(s[11]["inner"][0],("&&",("<","end",("this.markdown.size",)),
                                    ("operator==",("this.markdown.at","end"),"10")))
    expect(s[11]["inner"][1],("++","end"))
    expect(init(s[12],"feeds"),("-","end","at"))
    expect(init(s[14],"marker"),"tableContinuation")
    checked(early(s[16]["inner"][2],none)==("!","g.removed"),"a new join consumes a break")
    empty,part=s[17]["inner"]
    expect(empty,("&&",("&&",("!","g.length"),("==",("first.length",),"1")),("bodyLine","first")))
    tooShort=lower(early(part["inner"][0],none),{
        ("<",("-","feeds","g.removed"),"3"):"(Nat.ltb (feeds-removed) 3)"})
    reject=lower(early(s[18],none),{(">","feeds","2"):"(Nat.ltb 2 feeds)",
                  (">",("-","feeds","2"),"g.removed"):"(Nat.ltb removed (feeds-2))"})
    content,branch=s[19]["inner"]
    expect(content,"g.length")
    steps=branch["inner"]
    expect(init(steps[4],"next"),("this.bodyOwners.lineAt","from"))
    expect(init(steps[-4],"value"),("writeOwner","start","last","this.page.pureMarkdown"))
    checked(expr(init(steps[-3],"change"))[4:7]==((arrow("next","raw"),"first"),(arrow("next","raw"),"last"),
             ("move","value")),"only this paragraph")
    expect(steps[-2]["inner"][1]["inner"][1],("operator=","change.boundary",("make_shared",
       ("construct","Written::Boundary",("fields","at","end",("move","separator"))))))
    expect(init(s[20],"value"),("operator+",("operator+","10",("marker.toString",)),
           ("rect",("qMax","0",("-","2","feeds")),"10")))
    checked(expr(unique(s[21]["inner"]))[2][1:7]==("g.before","g.removed","0","at",
         ("+","at",("qMax","0",("-","feeds","2"))),"value"),"join interval")
    return f"""
Fixpoint breaks n : Text := match n with 0=>[] | S k=>LF::breaks k end.
Definition dropExtra feeds removed :=
 if {tooShort} then None else Some removed.
Definition seamCut (marker:Text) feeds removed :=
 if Nat.eqb removed 0 then None else
 if {reject} then None else
 Some (feeds-2,LF::(marker++breaks (2-feeds))).
"""


def extract_frame_break():
    page=methods("editor/writingpage.h","WritingPage",{"eraseBlankBoundary":2})
    end=editor_declaration("../document/markdownreader.cpp","Markdown::(anonymous namespace)::endOwner",
                           "FunctionDecl","endOwner",definition=True)["inner"][-1]["inner"]
    editor=methods("editor/editor.h","Editor",{"writeBreaks":2,"describeBodyInput":1})
    transform=editor_declaration("../document/sourceformat.cpp","SourceFormat::(anonymous namespace)::transform",
                                 "FunctionDecl","transform",definition=True)
    reader=editor_declaration("../document/markdownreader.cpp","Markdown::read","FunctionDecl","read",definition=True)
    return ("From Corelib Require Import Lists.ListDef.\nRequire Import EditRender Operations.\n"+
            blank_dispatch(page,end)+separator_program(editor)+read_program(transform,reader))


def read_program(transform,reader):
    # Select the actual assignment and consumer, including the skipped
    # blank line in transform and the format transfers after deleteChar.
    def layout_use(root,kind):
        return unique((s,i) for block in walk(root) if block.get("kind")=="CompoundStmt"
                      for s in [block.get("inner",[])] for i,n in enumerate(s)
                      if n.get("kind")==kind and n.get("inner") and
                      any(x.get("name")=="joinsNext" for x in walk(n["inner"][0])) and
                      (kind=="BinaryOperator" or expr(n["inner"][0])=="layout.joinsNext"))

    seq,i=layout_use(transform,"BinaryOperator")
    expect(seq[i-1],("=","layout.preparedRows",("-","i","firstRow")))
    expect(init(seq[i-3],"seam"),("+",("+","i","1"),("construct","int",("&&",("<","i","last"),
              ((("lines.at",("+","i","1")),"isEmpty"),)))))
    test=lower(expr(init(seq[i-2],"joins")),{"columns":"columns",
        ("<=","seam","last"):"found",
        ("operator==",("construct","QStringView",("operator[]","lines","seam")),"tableContinuation"):
           "(Operations.same line marker)"})
    expect(seq[i],("=","layout.joinsNext","joins"))
    seq,i=layout_use(reader,"IfStmt")
    expect(init(seq[i-1],"layout"),("columns.value",("++","n")))
    guard,join=seq[i]["inner"]
    expect(guard,"layout.joinsNext")
    seam,tail,branch=join["inner"]
    expect(init(seam,"seam"),("doc.findBlock",("+",("table.lastPosition",),"1")))
    expect(init(tail,"tail"),("seam.next",))
    ready=lower(expr(branch["inner"][0]),{("seam.isValid",):"valid",("==",("seam.length",),"1"):"empty",
        ("tail.isValid",):"next",((("construct","QTextCursor","tail"),"currentTable"),):"framed"})
    after,face,cursor,delete,block,style=branch["inner"][1]["inner"]
    expect(init(after,"after"),("tail.blockFormat",))
    expect(init(face,"face"),((("construct","QTextCursor","tail"),"blockCharFormat"),))
    expect(init(cursor,"join"),"seam")
    expect(delete,("join.deleteChar",))
    expect(block,("join.setBlockFormat","after"))
    expect(style,("join.setBlockCharFormat","face"))
    return f"""
Definition joinLine (columns found:bool) (line marker:Text) := {test}.
Definition fromRows columns marker (following:list Text) :=
 let rest:=match following with []::more=>more | _=>following end in
 match rest with
 | line::_=>joinLine columns true line marker
 | []=>joinLine columns false [] marker end.
Definition readJoin (joins valid empty next framed:bool) :=
 if joins then {ready} else false.
"""
