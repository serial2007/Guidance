"""Lower the two weighted descents of the live SemanticLines tree.

The data field of a proof node stores the payload length in this
projection. An offset includes one line feed per preceding physical
row. The last line has a virtual terminator only in the subtree sum.
"""
if __package__:
    from .frames import methods, expect, init, early, returned, checked
    from .viewport import expr, strip, unique, editor_declaration
else:
    from frames import methods, expect, init, early, returned, checked
    from viewport import expr, strip, unique, editor_declaration


def combine(n, op, name, value):
    checked(n.get("opcode")==op and list(map(expr,n["inner"]))==[name,value],
            "weighted update of "+name)


def descent(n, coord, summary):
    first, _, cond, _, loop = n["inner"]
    expect(init(first,"n"),("this.tree.get",))
    expect(cond, "n")
    measure, *middle, direction = loop["inner"]
    expect(init(measure,summary[0]),(summary[1],"n.left"))
    test, left, right = direction["inner"]
    expect(test, ("<",coord,summary[0]))
    expect(left, ("=","n",("n.left.get",)))
    *advance, step = right["inner"]
    expect(step, ("=","n",("n.right.get",)))
    return middle, advance


def extract_address():
    m = methods("editor/semanticlines.h","Logical::SemanticLines",
                {"position":1,"rowAt":1,"units":1,"length":0,"build":1})
    returned(m["units"][0],("if",("t.operator bool",),((("operator->","t"),"total"),"units"),"0"))
    returned(m["length"][0],("-",("units","this.tree"),"1"))
    _, _, start, split, last, rank, build = m["build"]
    expect(init(start,"start"),"0")
    stop, check, append, inc = split["inner"][1]["inner"]
    expect(init(stop,"end"),("construct","int",("owned.indexOf","10","start","default")))
    expect(check["inner"][0],("<","end","0"))
    checked(check["inner"][1]["kind"]=="BreakStmt","last physical line")
    expect(append,("ends.push_back","end"))
    expect(inc,("=","start",("+","end","1")))
    expect(last,("ends.push_back",("construct","int",("owned.size",))))
    expect(init(rank,"row"),"0")
    make, size, f = strip(build["inner"][0])["inner"]
    expect(make,"buildRange")
    expect(size,("construct","int",("ends.size",)))
    origin, _, storage, _, offset, length, classify, result = f["inner"][-1]["inner"]
    expect(init(origin,"from"),("if","row",("+",("operator[]","ends",("-","row","1")),"1"),"0"))
    expect(offset,("=","item.offset","from"))
    expect(storage,("operator=","item.storage","owned"))
    expect(classify,("item.classify",))
    returned(result,"item")
    expect(length,("=","item.units",("+",("-",("operator[]","ends",("++","row")),"from"),"1")))
    # The accessor consumes ends[row] and increments afterwards.
    subscript = strip(length["inner"][1]["inner"][0])["inner"][0]
    access = strip(strip(subscript)["inner"][-1])
    checked(access.get("isPostfix"), "physical row increment order")
    sum_decl = editor_declaration("semanticlines.h","Logical::SemanticDetail::Lines::operator+",
                                  "CXXMethodDecl","operator+")
    body = unique(x for x in sum_decl["inner"] if x["kind"]=="CompoundStmt")
    expect(body["inner"][1],("=","out.units",("+","this.units","b.units")))
    bad, final, zero, loop, missing = m["position"]
    checked(early(bad,("-","1"))==("||",("<","row","0"),(">","row",("this.rows",))),"bound rank")
    checked(early(final,("this.length",))==("==","row",("this.rows",)),"virtual end")
    expect(init(zero,"offset"),"0")
    returned(missing,("-","1"))
    middle, advance = descent(loop,"row",("i","count"))
    checked(early(unique(middle),("+","offset",("units","n.left")))==("==","row","i"),"at rank")
    plus, minus = advance
    combine(plus,"+=","offset",("+",("units","n.left"),"n.value.units"))
    combine(minus,"-=","row",("+","i","1"))
    bad, zero, loop, missing = m["rowAt"]
    checked(early(bad,("-","1"))==("||",("<","pos","0"),(">","pos",("this.length",))),"bound position")
    expect(init(zero,"rank"),"0")
    returned(missing,("-","1"))
    middle, advance = descent(loop,"pos",("offset","units"))
    checked(not middle,"unexpected access")
    plus, minus, hit, inc, subtract = advance
    combine(plus,"+=","rank",("count","n.left"))
    combine(minus,"-=","pos","offset")
    checked(early(hit,"rank")==("<","pos","n.value.units"),"one row owns its terminal edge")
    expect(inc,("++","rank"))
    combine(subtract,"-=","pos","n.value.units")
    return """Require Import FenceLookup RankProgram.
Fixpoint mass t :=
  match t with Leaf=>0 | Node l n _ r=>mass l+S n+mass r end.
Fixpoint byRank t row offset : option nat*nat :=
  match t with
  | Leaf=>(None,0)
  | Node l n _ r=>
    if Nat.eqb row (nodes l) then (Some (offset+mass l),1) else
    let '(answer,steps):=if Nat.ltb row (nodes l) then byRank l row offset
                         else byRank r (row-(nodes l+1)) (offset+(mass l+S n)) in
    (answer,S steps)
  end.
Fixpoint byUnit t pos rank : option nat*nat :=
  match t with
  | Leaf=>(None,0)
  | Node l n _ r=>
    if Nat.ltb pos (mass l) then
      let '(answer,steps):=byUnit l pos rank in (answer,S steps)
    else let atRow:=rank+nodes l in let rel:=pos-mass l in
      if Nat.ltb rel (S n) then (Some atRow,1) else
      let '(answer,steps):=byUnit r (rel-S n) (S atRow) in (answer,S steps)
  end.
Definition position t arg :=
  match arg with
  | Some i=>if Nat.ltb (nodes t) i then None else
            if Nat.eqb i (nodes t) then Some (mass t-1) else fst (byRank t i 0)
  | None=>None end.
Definition rowAt t arg :=
  match arg with
  | Some i=>if Nat.ltb (mass t-1) i then None else fst (byUnit t i 0)
  | None=>None end.
"""
