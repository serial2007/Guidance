"""Actual table command registration, physical coordinates and write order."""
if __package__:
    from .frames import methods, init, expect, early, returned, arrow
    from .viewport import expr, checked, strip, walk, unique
else:
    from frames import methods, init, expect, early, returned, arrow
    from viewport import expr, checked, strip, walk, unique


def program(m):
    live,fallback=m["matches"]
    checked(early(live,("operator==","this.owner","grid"))==("this.owner.operator bool",),
            "live table identity")
    returned(fallback,("||",("&&",(">=","this.opening","0"),
             ("==",("visible.original",("-",("grid.firstPosition",),"1")),"this.opening")),
             ("&&",(">=","this.closing","0"),("==",("visible.original",("grid.lastPosition",)),"this.closing"))))
    b=m["publishTableCommand"]
    ranges=init(b[3],"boundaries")["inner"][-1]["inner"]
    loop=ranges[3]["inner"][-1]["inner"]
    expect(init(loop[0],"part"),("subscript","spans","i"))
    before,scan=loop[1]["inner"]
    expect(before,("<","row","part.first"))
    find=("text.indexOf","10","pos","default")
    expect(scan["inner"][0],("=","pos",("+",find,"1")))
    expect(scan["inner"][-1],("++","row"))
    expect(init(loop[2],"start"),"pos")
    _,_,cond,step,body=loop[3]["inner"]
    expect(cond,("<=","row",("operator+","part.first","part.rows")))
    expect(step,("++","row"))
    expect(init(body["inner"][0],"end"),find)
    expect(body["inner"][1],("=","pos",("if",("<","end","0"),
           ("+",("construct","int",("text.size",)),"1"),("+","end","1"))))
    expect(loop[4],("ranges.append",("fields","start",("-","pos","1"))))
    target=b[13]["inner"][-1]["inner"]
    predicate=init(target[3],"proof")["inner"][-1]["inner"][-1]["inner"][0]
    raw=("operator[]","raw","i")
    returned(predicate,("&&",("&&",("==","c.rows",(raw,"rows")),
             ("==","c.columns",(raw,"columns"))),("c.matches","grid","visible")))
    expect(target[4]["inner"][0],("operator==","proof",("issued.cend",)))
    fail=target[4]["inner"][1]["inner"]
    checked(fail[0]["inner"][1]["kind"]=="ContinueStmt","no grant for an unissued shape")
    returned(fail[1],False)
    expect(target[5]["inner"][0],("!",(((("operator->","proof"),"projection"),"fits"),
           ("grid.rows",),("grid.columns",))))
    call=strip(strip(target[-2]["inner"][0])["inner"][0])["inner"]
    for arg,obj,field in zip(call[1:4],("markdown","prior","output"),("from","prev","to")):
        expect(arg,(("this." if field=="from" else "")+obj+".mid",field+".start",
                 ("-",field+".end",field+".start")))
    expect(call[4],(raw,"columns"))
    expect(call[5]["inner"][-1]["inner"][0],
           ("changes.append",("fields",("+","from.start","at"),"removed","value")))
    checked(early(b[23]["inner"][-1],False)==("!",("builder.replace","c.first","c.removed","c.inserted","default")),
            "bound changes use RangeBuilder")
    expect(init(b[24],"candidate"),((("move","builder"),"commit"),))
    expect(b[29]["inner"][-1],("command.replace",arrow("it","first"),arrow("it","removed"),((arrow("it","inserted"),"size"),)))
    checked(early(b[31],False)==("||",("!",("edit.stage",("operator*","candidate"))),
        ("!",((("move","edit"),"commit"),("defaultValue","QString")))),"checked publication")
    return """From Corelib Require Import Lists.ListDef.
Require Import EditRender.
Definition matchOwner (live same left right:bool) :=
  if live then same else orb left right.
Definition issued (oldRows oldColumns rows columns:nat) live same left right :=
  andb (andb (Nat.eqb oldRows rows) (Nat.eqb oldColumns columns))
       (matchOwner live same left right).
Fixpoint skipRows (start:nat) (rows:list Text) :=
  match rows with
  | []=> start
  | l::ls=>skipRows (S(start+length l)) ls
  end.
Definition physicalRange prefix rows :=
  let start:=skipRows 0 prefix in (start,skipRows start rows-1).
Definition tableWrite (s:Text) start local count value :=
  splice s (start+local) count value.
"""


def extract_table_frame():
    return program({**methods("editor/editor.h","Editor",{"publishTableCommand":2}),
                    **methods("editor/editor.h","Editor::TableCommand",{"matches":2})})
