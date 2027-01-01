"""The historical table reader maps increasing physical row numbers
to original UTF-16 starts. Whether a row actually forms a header stays
a parser observation. A header decision cannot supply a raw offset."""
if __package__:
    from .viewport import editor_declaration,walk
    from .frames import init,expect,checked,expr,unique,returned
else:
    from viewport import editor_declaration,walk
    from frames import init,expect,checked,expr,unique,returned


def extract_table_anchors():
    m={}
    for name in ("tableStarts","tableRows","transform"):
        owner="SourceFormat::"+("(anonymous namespace)::" if name=="transform" else "")
        m[name]=editor_declaration("../document/sourceformat.cpp",owner+name,
             "FunctionDecl",name,definition=True)["inner"][-1]["inner"]
    return lower(m)


def lower(m):
    empty,begin,scan,done=m["tableStarts"]
    expect(init(empty,"result"),("defaultValue","QList<int>"))
    checked([(v["name"],expr(v["inner"][0])) for v in begin["inner"]]==
            [("line","0"),("pos","0")],"first physical row")
    expect(scan["inner"][1]["inner"][0]["inner"][-1],("tableRows","text"))
    loop,send=scan["inner"][-1]["inner"]
    expect(loop["inner"][0],("<","line","table.first"))
    checked(loop["kind"]=="WhileStmt" and list(map(expr,loop["inner"][1]["inner"]))==
            [("=","pos",("+",("text.indexOf","10","pos","default"),"1")),("++","line")],
            "advance one LF at a time")
    expect(send,("result.append","pos"))
    returned(done,"result")
    init_,transform,finish=m["tableRows"]
    expect(init(init_,"spans"),("defaultValue","QList<TableRows>"))
    expect(transform,("transform","text",False,("defaultValue","const Columns"),"0",("-","1"),
        ("defaultValue","const QString"),("defaultValue","const QString"),("&","spans"),
        "default","default","default"))
    returned(finish,"spans")
    t=m["transform"]
    expect(init(t[6],"lines"),("text.split","10","default","default"))
    expect(init(t[16],"blocks"),("defaultValue","QList<QPair<int, int>>"))
    expect(t[18]["inner"][0],("&&","formulas",("mayHaveFormula","text")))
    initial,_,test,step,body=t[23]["inner"]
    expect(init(initial,"i"),"0")
    expect(test,("<","i",("lines.size",)))
    expect(step,("++","i"))
    b=body["inner"]
    expect(init(b[17],"firstRow"),"i")
    expect(b[18]["inner"][0],("!",("marker.isEmpty",)))
    expect(b[23],("++","i"))
    expect(b[25]["inner"][0],"tables")
    expect(b[25]["inner"][1],("tables.append",("fields","firstRow",("construct","int",("rows.size",)),
          ("construct","int",("header.size",)),("move","literalRows"))))
    # The only non-unit assignments are disabled here: no formula pass,
    # empty lineBreak and empty marker. Each other iteration moves forward.
    assignment=[expr(n) for n in walk(body) if n.get("kind") in ("BinaryOperator","CompoundAssignOperator")
                and n.get("opcode") in ("=","+=","-=") and
                n["inner"][0].get("referencedDecl",{}).get("name")=="i"]
    checked(assignment==[("=","i","end"),("=","i",("-","next","1")),("=","i","seam")],
            "physical row cursor")
    return PROGRAM


PROGRAM="""From Corelib Require Import Lists.ListDef.
Require Import EditRender CallbackProgram.
Definition physicalStarts s:=0::starts 0 s.
(* skipn advances the row cursor and its raw LF cursor together.
   The unused None case captures running out of physical starts. *)
Fixpoint convert line (positions ranks:list nat):option (list nat) :=
 match ranks with
 | []=>Some []
 | i::more=>match skipn (i-line) positions with
   | []=>None
   | at_::tail=>option_map (cons at_) (convert i (at_::tail) more)
   end
 end.
Fixpoint headers (observed:nat->bool) line (positions:list nat) :=
 match positions with []=>[]
 | _::tail=>let more:=headers observed (S line) tail in
    if observed line then line::more else more end.
Definition tableStarts observed s:=
 let positions:=physicalStarts s in
 convert 0 positions (headers observed 0 positions).
"""
