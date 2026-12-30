"""Lower the top-level fence lexer from the shipped C++ header.

A QStringView loop is interpreted by consuming a suffix. The index guard
must precede every subscript. A signed width is represented by (kind,n);
n counts the units past the three mandatory delimiters. The input is a
physical row, before the optional terminal CR is taken off.
"""
if __package__:
    from .frames import methods, init, expect, early, returned
    from .viewport import expr, strip, checked
else:
    from frames import methods, init, expect, early, returned
    from viewport import expr, strip, checked


def increasing(node, limit, name):
    cond, step = node["inner"]
    checked(node["kind"] == "WhileStmt", name)
    expect(step, ("++", name))
    op, safe, test = expr(cond)
    checked(op == "&&" and safe == limit, "read before bounds check")
    return test


def extract_fences():
    m = methods("document/fenceboundary.h", "RawCode::FenceBoundary",
                {"read": 1, "closes": 1, "consume": 1, "enclosingWidth": 2})
    fits, chop, start, spaces, guard, end, run, count, kind, reject, pad, result = m["read"]
    checked(early(fits, ("fields", "fieldDefault","fieldDefault")) ==
            (">=",("line.size",),("max",)), "signed marker limit")
    condition, drop = chop["inner"]
    ends, cr = expr(condition)
    checked(chop["kind"] == "IfStmt" and ends == "line.endsWith", "terminal CR")
    expect(drop, ("line.chop","1"))
    expect(init(start,"first"), "0")
    size = ("line.size",)
    at = ("operator[]", "line", "first")
    here = ("operator[]", "line", "end")
    limit = ("&&", ("<","first",size), ("<","first","4"))
    sep, unit, space = increasing(spaces, limit, "first")
    checked((sep,unit) == ("operator==",at), "space run")
    none = ("fields", "fieldDefault","fieldDefault")
    op, bound, candidates = early(guard, none)
    checked((op,bound) == ("||", ("||", (">","first","3"), (">",("+","first","3"),size))),
            "maximum indentation and minimum width")
    both, left, right = candidates
    checked(both == "&&" and left[:2] == right[:2] == ("operator!=",at), "marker alphabet")
    tick, wave = left[2], right[2]
    expect(init(end,"end"), ("+","first","1"))
    checked(increasing(run, ("<","end",size), "end") == ("operator==",here,at), "marker run")
    expect(init(count,"width"), ("-","end","first"))
    expect(init(kind,"tick"), ("operator==",at,tick))
    checked(early(reject,none) == ("||", ("<","width","3"), ("&&","tick",
            ((("line.mid","end","default"),"contains"),tick,"default"))), "language check")
    either, a, b = increasing(pad, ("<","end",size), "end")
    checked(either == "||" and a[:2] == b[:2] == ("operator==", here), "right padding")
    returned(result, ("fields", ("if","tick","width",("-","width")), ("==","end",size)))
    magnitude, closes = m["closes"]
    magnitude = init(magnitude, "width")
    checked(magnitude["kind"] == "LambdaExpr", "signed width")
    returned(magnitude["inner"][-1]["inner"][0], ("if",("<","n","0"),("-","n"),"n"))
    returned(closes, ("&&","active",("closes","this.bare",
        ("==",("<","active","0"),("<","this.marker","0")),
        ("operator()","width","active"),("operator()","width","this.marker"))))
    active, assign, has = m["consume"]
    state, inside = active["inner"]
    expect(state, "active")
    closing, ok = inside["inner"]
    checked(list(map(expr,closing["inner"])) == [("this.closes","active"),("=","active","0")],
            "payload must not open another fence")
    returned(ok, True)
    expect(assign, ("=","active","this.marker"))
    returned(has, ("!=","active","0"))
    extent, advance = m["enclosingWidth"]
    expect(init(extent, "width", "const qint64"),
           ("if",("<","this.marker","0"),("-",("construct","qint64","this.marker")),"this.marker"))
    returned(advance, ("if",("closes","this.bare",("==",("<","this.marker","0"),"tilde"),
                            "current","width"),("+","width","1"),"current"))
    return f"""From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel.
Fixpoint rowText (s:Text) :=
  match s with
  | []=>[]
  | x::xs=>match xs with []=>if Nat.eqb x {cr} then [] else [x] | _=>x::rowText xs end
  end.
Fixpoint indent (remaining:nat) (s:Text) :=
  match remaining,s with
  | 0,_=>None
  | S n,x::rest=>if Nat.eqb x {space} then indent n rest else Some s
  | _,[]=>Some []
  end.
Fixpoint countRun (unit:nat) (s:Text) : nat * Text :=
  match s with
  | []=>(0,[])
  | x::tail=>if Nat.eqb x unit then
      let '(n,rest):=countRun unit tail in (S n,rest)
      else (0,s)
  end.
Fixpoint endPad (s:Text) :=
  match s with []=>true | x::rest=>
    if orb (Nat.eqb x {a[2]}) (Nat.eqb x {b[2]}) then endPad rest else false end.
Fixpoint containsTick (s:Text) :=
  match s with []=>false | x::rest=>if Nat.eqb x {tick} then true else containsTick rest end.
Definition classifyRun (ch:nat) (rest:Text) :=
  if andb (negb (Nat.eqb ch {tick})) (negb (Nat.eqb ch {wave})) then None else
  let '(more,info):=countRun ch rest in
  let tick:=Nat.eqb ch {tick} in
  if orb (Nat.ltb (S more) 3) (andb tick (containsTick info)) then None else
  Some (mark (negb tick) (more-2) (endPad info)).
Definition nativeRow (s:Text) :=
  match indent 4 s with
  | Some (ch::x::y::tail)=>classifyRun ch (x::y::tail)
  | _=>None
  end.
Definition readFence (s:Text) := nativeRow (rowText s).
Definition checkedFence limit s := if Nat.leb limit (length s) then None else readFence s.
Definition enclosingWidth (wave:bool) current (token:option Marker) :=
  match token with
  | None=>current
  | Some m=>
    let width:=3+extra m in
    if Kernel.closes (bare m) (if wave then tilde m else negb (tilde m)) current width
    then S width else current
  end.
Definition nativeCloses (m t:Marker) :=
  Kernel.closes (bare t) (if tilde m then tilde t else negb (tilde t))
                (3+extra m) (3+extra t).
Definition consume (active token:option Marker) : bool * option Marker :=
  match active with
  | Some m=>(true,match token with
    | Some t=>if nativeCloses m t then None else active
    | _=>active end)
  | None=>(match token with Some _=>true | None=>false end,token)
  end.
"""

def language_program(header):
    if __package__:
        from .viewport import editor_declaration, unique
    else:
        from viewport import editor_declaration, unique

    def body(name):
        f = editor_declaration(header, "RawCode::" + name, "FunctionDecl", name)
        return unique(n for n in f["inner"] if n["kind"] == "CompoundStmt")["inner"]

    branch, = body("languageEscape")
    cond, cases = branch["inner"]
    checked(branch["kind"] == "SwitchStmt", "language alphabet")
    expect(cond, "unit")
    *items, default = cases["inner"]
    checked(default["kind"] == "DefaultStmt", "unquoted units")
    returned(default["inner"][0], ("defaultValue", "QStringView"))
    entries = []
    for item in items:
        unit, result = item["inner"]
        checked(item["kind"] == "CaseStmt" and result["kind"] == "ReturnStmt"
                and unit["kind"] == "ConstantExpr", "language entry")
        string, = strip(result["inner"][0])["inner"]
        checked(string["kind"] == "StringLiteral" and string["value"].startswith('u"&#')
                and string["value"].endswith(';"'), "numeric HTML entity")
        chars = " :: ".join(str(ord(ch)) for ch in string["value"][2:-1])
        entries.append(f'| {unit["value"]}=>{chars} :: nil')
    init_string, reserve, loop, done = body("languageToken")
    expect(init(init_string, "result"), ("defaultValue", "QString"))
    expect(reserve, ("result.reserve", ("language.size",)))
    checked(loop["kind"] == "CXXForRangeStmt", "token traversal")
    expect(loop["inner"][1]["inner"][0]["inner"][-1], "language")
    escape, dispatch = loop["inner"][-1]["inner"]
    expect(init(escape, "escaped"), ("languageEscape", ("ch.unicode",)))
    checked(list(map(expr, dispatch["inner"])) == [
        ("escaped.isEmpty",), ("operator+=", "result", "ch"),
        ("operator+=", "result", "escaped")], "append one escaped or literal unit")
    returned(done, "result")
    return """Definition quoteUnit (x:nat) : Text :=
  match x with
  """ + "\n  ".join(entries) + """
  | _=>[x]
  end.
Definition token (language:Text) := flat_map quoteUnit language.
"""


def extract_fence_program():
    return extract_fences() + language_program("../document/rawcode.h") + field_program("../document/rawcode.h")

def field_program(path):
    if __package__:
        from .viewport import editor_declaration, unique, walk
    else:
        from viewport import editor_declaration, unique, walk

    def body(name):
        f = editor_declaration(path, "RawCode::LanguageField::" + name, "CXXMethodDecl", name)
        return unique(n for n in f["inner"] if n["kind"] == "CompoundStmt")["inner"]
    ws, = body("space")
    returned(ws, ("||", ("operator==","c","32"), ("operator==","c","9")))
    pos, indent, a, skip, z, pad, bounds = body("read")
    expect(init(pos, "i"), "0")
    expect(init(a, "first"), "i")
    expect(init(z, "end"), "i")
    valid = ("<", "i", ("info.size",))
    test = ("space", ("operator[]", "info", "i"))
    for loop, guard in [(indent,test), (skip,("!",test)), (pad,test)]:
        checked(increasing(loop,valid,"i")==guard, "token range")
    returned(bounds, ("fields","first","end",valid))
    spell, = body("spelling")
    q = strip(spell["inner"][0])
    checked(q["kind"]=="ConditionalOperator","label choice")
    cond, empty, regular = q["inner"]
    expect(cond, ("&&",("label.isEmpty",),"this.suffix"))
    expect(regular, ("languageToken","label"))
    expect(strip(empty)["inner"][0], "languageToken")
    checked(unique(n for n in walk(empty) if n["kind"]=="StringLiteral")["value"]=='u" "',
            "empty language preceding attributes")
    return """
Definition blankUnit (x:nat) := orb (Nat.eqb x 32) (Nat.eqb x 9).
Fixpoint takeWhile (p:nat->bool) (s:Text) : Text*Text :=
  match s with
  | []=>([],[])
  | x::xs=>if p x then let '(l,r):=takeWhile p xs in (x::l,r) else ([],s)
  end.
Definition nonempty (s:Text) := match s with []=>false | _::_=>true end.
Definition field info :=
  let '(leftSide,rest):=takeWhile blankUnit info in
  let '(previous,attrs):=takeWhile (fun c=>negb (blankUnit c)) rest in
  (leftSide,previous,attrs,nonempty (snd (takeWhile blankUnit attrs))).
Definition spellLabel suffix label :=
  if andb (negb (nonempty label)) suffix then token [32] else token label.
"""
