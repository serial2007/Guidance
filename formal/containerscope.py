"""Extract InlineContext's container transitions and tight-list admission.

A matched prefix is lowered to a split at a code-unit count. The two
anchored regular expressions have a fixed ASCII grammar here: unrecognized
changes must fail the extraction, not inherit a previous proof.
"""
import json
import shlex
import subprocess
if __package__:
    from .native import CLANG
    from .frames import methods, init, expect, returned
    from .viewport import ROOT, expr, strip, checked, walk, unique, lower
else:
    from native import CLANG
    from frames import methods, init, expect, returned
    from viewport import ROOT, expr, strip, checked, walk, unique, lower


def helpers():
    flags = shlex.split(subprocess.check_output(["pkg-config", "--cflags", "Qt6Widgets"], text=True))
    raw = subprocess.check_output([*CLANG, "-fsyntax-only", "-I", str(ROOT/"src"), *flags,
        "-Xclang", "-ast-dump=json", "-Xclang", "-ast-dump-filter=SourceFormat::(anonymous namespace)::",
        str(ROOT/"src/document/sourceformat.cpp")], text=True)
    result = {}
    decoder = json.JSONDecoder()
    i = 0
    while i < len(raw):
        if raw[i].isspace():
            i += 1
            continue
        node, i = decoder.raw_decode(raw, i)
        name = node.get("name")
        if name in {"quotePrefix", "listItem", "deepIndent", "nextColumn", "contentColumn", "transform"}:
            checked(name not in result, name)
            result[name] = node
    return result


def initializers(stmt):
    return [(item["name"], expr(unique(item["inner"]))) for item in stmt["inner"]]


def stop(stmt, condition):
    test, branch = stmt["inner"]
    checked(stmt["kind"] == "IfStmt" and branch["kind"] == "BreakStmt", "stop scanning")
    expect(test, condition)


def spaces_loop(start, loop, limit):
    expect(init(start, "spaces"), "0")
    test, step = loop["inner"]
    checked(loop["kind"] == "WhileStmt", "count indentation")
    expect(test, ("&&", ("&&", ("<", "spaces", limit), ("<", "spaces", ("line.size",))),
                  ("operator==", ("operator[]", "line", "spaces"), "32")))
    expect(step, ("++", "spaces"))


def verify_helpers(h):
    def block(name):
        return unique(x for x in h[name]["inner"] if x["kind"] == "CompoundStmt")["inner"]
    for name, pattern in (("listItem", r"^(\t*)(?:[-+*]|(\d{1,9})[.)])(?:[ \t]+|$)"),
                          ("quotePrefix", r"^ {0,3}>[ \t]?")):
        regex = strip(unique(h[name]["inner"]))
        syntax, options = regex["inner"]
        expect(options, "default")
        literal = unique(n for n in walk(syntax) if n["kind"] == "StringLiteral")
        checked(json.loads(literal["value"]) == pattern, "container prefix grammar")
    start, loop, result = block("deepIndent")
    spaces_loop(start, loop, "4")
    returned(result, (">=", ("+", "overhang", "spaces"), "4"))
    returned(unique(block("nextColumn")), ("if", ("operator==", "ch", "9"),
             ("-", ("+", "column", "4"), ("%", "column", "4")), ("+", "column", "1")))
    start, loop, result = block("contentColumn")
    checked(initializers(start) == [("width", "start"), ("markerEnd", "start")], "content origin")
    expect(unique(loop["inner"][1]["inner"])["inner"][-1], "prefix")
    advance, mark = loop["inner"][-1]["inner"]
    expect(advance, ("=", "width", ("nextColumn", "width", "ch")))
    expect(mark["inner"][0], ("!", ("ch.isSpace",)))
    expect(mark["inner"][1], ("=", "markerEnd", "width"))
    returned(result, ("if", ("==", "width", "markerEnd"), ("+", "markerEnd", "1"), "width"))
    # Verify that the actual Markdown preparation phase advances this
    # machine, including the partially consumed tab in literal code.
    rows = unique(n for n in block("transform") if n["kind"] == "ForStmt")
    body = rows["inner"][-1]["inner"]
    expect(init(body[0], "line"), ("operator[]", "lines", "i"))
    expect(init(body[2], "parsed"), ("context.scan", "line"))
    expect(init(body[3], "payload"), ((("construct", "QStringView", ("operator[]", "lines", "i")),
                                     "sliced"), "parsed.prefix"))
    literal, code = body[5]["inner"]
    expect(literal, ("||", ("||", ("==", "parsed.kind", "Close"), ("==", "parsed.kind", "Payload")),
                     ("&&", ("==", "parsed.kind", "Open"), ("!", "parsed.prefix"))))
    protect = code["inner"][1]["inner"][2]
    expect(protect["inner"][0], ("&&", ("&&", ("&&", ("==", "parsed.kind", "Payload"),
            ("!", ("marker.isEmpty",))), ("deepIndent", "payload", "parsed.overhang")),
            ((("read", ("payload.trimmed",)), "closes"), ("context.delimiter",))))
    replace, at, length, space = strip(unique(protect["inner"][1]["inner"]))["inner"]
    expect(replace, "line.replace")
    expect(at, ("+", "parsed.prefix", ("qMax", "0", ("-", "fenceIndent", "parsed.overhang"))))
    expect(length, "1")
    checked(unique(n for n in walk(space) if n["kind"] == "StringLiteral")["value"] == '"ws0020"',
            "literal space protected on the parser copy")
    tabs = protect["inner"][2]["inner"][1]["inner"]
    expect(init(tabs[0], "column"), "parsed.overhang")
    checked(code["inner"][-1]["kind"] == "ContinueStmt", "opaque rows never reach the table parser")


    # Reader and binding consume identical rows. A query may not advance
    # the caller's context before its own scope and arity are known.
    nextRow=("operator[]","lines",("+","i","1"))
    at=("context.tableContinuation",nextRow)
    alignment, header=body[11:13]
    expect(init(alignment,"alignment"),("if",("&&",("&&",("&&",("&&",("&&",("&&",
        (">=","i","first"),("<","i","last")),("==","parsed.kind","Prose")),
        ("!",("deepIndent","payload","parsed.overhang"))),("!",("payload.startsWith","9"))),
        ("payload.contains","124","default")),at),
        ("separator",("row",nextRow,"default"),("!",("alignments.isEmpty",))),("rect",)))
    expect(init(header,"header"),("if",("alignment.isEmpty",),("rect",),
                                      ("row","line",("construct","int",("alignment.size",)))))
    loops=[n for n in walk(rows) if n.get("kind")=="WhileStmt" and
           any(x.get("name")=="tableContinuation" for x in walk(n["inner"][0]))]
    checked(len(loops)==2,"both table readers must test container continuity")
    for loop,name in zip(loops,("fields","cells")):
        test, scan=loop["inner"]
        expect(test,("&&",("<","i","last"),at))
        fields,end=scan["inner"][:2]
        expect(init(fields,name),("row",nextRow,("construct","int",("header.size",))))
        mismatch=("!",("fieldCount",("header.size",),(name+".size",),("trailingEmptyCell",nextRow)))
        if name=="fields":
            # After literal protection, the reader must see full-width rows.
            stop(end,mismatch)
        else:
            expect(end["inner"][0],mismatch)
            reject,hold,reserve,advance=end["inner"][1]["inner"]
            trimmed=((("tablePayload",nextRow),"trimmed"),)
            stop(reject,("!",("repairRow",("cells.size",),((trimmed,"startsWith"),"124"))))
            expect(hold,("literalRows.insert",("++","i")))
            expect(reserve,("rows.append",("construct","QStringList",("header.size",))))
            checked(advance["kind"]=="ContinueStmt","retain the active header")
    formatLoop=body[-1]["inner"][-1]["inner"][1]
    original,retain,cut,write=formatLoop["inner"][-1]["inner"]
    expect(retain["inner"][0],("literalRows.contains",("+","firstRow","r")))
    keep,skip=retain["inner"][1]["inner"]
    expect(keep,("operator<<","output","original"))
    checked(skip["kind"]=="ContinueStmt","no formatting of damaged rows")
    expect(init(original,"original"),("lines.at",("+","firstRow","r")))
    expect(init(cut,"column"),("-",((((("tablePayload","original"),"trimmed"),),"data"),),
                               ("original.constData",)))
    expect(write,("operator<<","output",("operator+",("original.left","column"),("formatted.at","r"))))


def verify_scan(m):
    returned(unique(m["allowsMarkup"]), ("==", (("this.scan", "line"), "kind"), "Prose"))
    setup, scan=m["scan"]
    expect(init(setup,"intact"),False)
    returned(scan,("this.scanWithParents","line","intact"))
    size, columns, parents, outcome, truncate, active, extend, final = m["scanWithParents"]
    expect(outcome,("=","intact",("==","depth",("this.containers.size",))))
    gate, copy, flag, read, payload, answer = m["tableContinuation"]
    expect(gate["inner"][0],("!",("line.contains","124","default")))
    returned(gate["inner"][1],False)
    expect(init(copy,"next"),("*","this"))
    expect(init(flag,"intact"),False)
    expect(init(read,"parsed"),("next.scanWithParents","line","intact"))
    expect(init(payload,"payload"),("line.sliced","parsed.prefix"))
    returned(answer,("&&",("&&",("&&",("&&","intact",("==","parsed.kind","Prose")),
            ("==",("next.containers.size",),("this.containers.size",))),
            ("!",("deepIndent","payload","parsed.overhang"))),("!",("payload.startsWith","9"))))
    expect(init(size, "size"), ("line.size",))
    checked(initializers(columns) == [("depth", "0"), ("base", "0"), ("overhang", "0")], "start of row")
    checked(parents["kind"] == "CXXForRangeStmt", "ordered ancestors")
    expect(unique(parents["inner"][1]["inner"])["inner"][-1], ("as_const", "this.containers"))
    parent, next_level = parents["inner"][-1]["inner"]
    expect(next_level, ("++", "depth"))
    kind, prefix, indent = parent["inner"]
    expect(kind, ("!", "width"))
    deep = ("deepIndent", "line", "overhang")
    match = ("quotePrefix.matchView", "line", "default", "default", "default")
    def quote(steps):
        start, detect, missing, *extra, skip, reset = steps
        stop(start, deep)
        expect(init(detect, "quote"), match)
        stop(missing, ("!", ("quote.hasMatch",)))
        expect(skip, ("operator=", "line", ("line.sliced", ("quote.capturedEnd", "default"))))
        expect(reset, ("=", "base", ("=", "overhang", "0")))
        return list(map(expr, extra))
    checked(quote(prefix["inner"]) == [], "consume existing quote")
    start, consume, missing, spare, width, skip = indent["inner"]
    checked(initializers(start) == [("col", "overhang"), ("n", "0")], "tab carry")
    test, advance = consume["inner"]
    room = ("&&", ("<", "col", "width"), ("<", "n", ("line.size",)))
    at = ("operator[]", "line", "n")
    expect(test, ("&&", room, ("||", ("operator==", at, "32"), ("operator==", at, "9"))))
    expect(advance, ("=", "col", ("-", ("nextColumn", ("+", "base", "col"),
           ("operator[]", "line", ("++", "n"))), "base")))
    checked(unique(x for x in walk(advance) if x.get("opcode") == "++")["isPostfix"], "read before advancing")
    stop(missing, room)
    expect(spare, ("=", "overhang", ("qMax", "0", ("-", "col", "width"))))
    expect(width, ("+=", "base", "width"))
    expect(skip, ("operator=", "line", ("line.sliced", "n")))
    lost, drop = truncate["inner"]
    expect(lost, ("<", "depth", ("this.containers.size",)))
    checked(list(map(expr, drop["inner"])) == [("this.containers.resize", "depth"),
            ("=", "this.fence", "0")], "drop fence with its owner")
    exists, body = active["inner"]
    expect(exists, "this.fence")
    close, answer = body["inner"]
    read = ((("read", "line"), "consume"), "this.fence")
    checked(list(map(expr, close["inner"])) == [("!", deep), read], "only a physical closer")
    def result(node, role):
        returned(node, ("fields", role, "overhang", ("-", "size", ("line.size",))))
    result(answer, ("if", "this.fence", "Payload", "Close"))
    test, body = extend["inner"]
    expect(test, ("!", ("line.isEmpty",)))
    begin, spaces, empty, at, choose = body["inner"]
    spaces_loop(begin, spaces, "3")
    stop(empty, ("==", "spaces", ("line.size",)))
    expect(init(at,"ch"), ("operator[]", "line", "spaces"))
    arrow, append, rest = choose["inner"]
    expect(arrow, ("operator==", "ch", "62"))
    checked(quote(append["inner"]) == [("this.containers.append", "0")], "new quote")
    marker, append, candidate = rest["inner"]
    condition = strip(marker)
    checked(condition["opcode"] == "||", "list prefix")
    digit, symbol = condition["inner"]
    expect(digit, ("ch.isDigit",))
    checked(symbol["inner"][0]["name"] == "contains" and
            unique(n for n in walk(symbol) if n["kind"] == "StringLiteral")["value"] == 'u"-+*\\t"',
            "list marker alphabet")
    expect(symbol["inner"][1], "ch")
    prefix, missing, after, push, step, clear, skip = append["inner"]
    expect(init(prefix, "marker"), ("listItem.matchView", ("line.sliced", "spaces"),
                                   "default", "default", "default"))
    stop(missing, ("!", ("marker.hasMatch",)))
    expect(init(after, "next"), ("contentColumn", ("+", ("+", "base", "overhang"), "spaces"),
                                  ("marker.capturedView", "default")))
    expect(push, ("this.containers.append", ("-", "next", "base")))
    expect(step, ("=", "base", "next"))
    expect(clear, ("=", "overhang", "0"))
    expect(skip, ("operator=", "line", ("line.sliced", ("+", "spaces", ("marker.capturedEnd","default")))))
    attempt, done = candidate["inner"]
    checked(done["kind"] == "BreakStmt", "no new owner")
    test, effect = attempt["inner"]
    expect(test, ("&&", ("!", deep), read))
    save, answer = effect["inner"]
    expect(save, ("=", "this.openingIndent", ("+", "overhang", "spaces")))
    result(answer, "Open")
    result(final, "Prose")


def reader(m):
    # Both the text event and a span opening may be the first observation
    # after the list's previous block. No pending font may cross this cut.
    for name in ("open","text"):
        expect(m[name][0], ("this.ensureInlineOwner",))
    returned(unique(m["itemPending"]), ("&&", ("!", ("this.lists.isEmpty",)),
                                        (("this.lists.last",), "pending")))
    check, emit = unique(m["ensureInlineOwner"])["inner"]
    condition = lower(expr(check), {
        ("this.itemPending",): "pending", "this.inlineClosed": "closed",
        ("this.lists.isEmpty",): "noList", "this.grid": "table",
        "this.htmlBlock": "html", "this.literalCode": "code"})
    expect(emit, ("this.paragraph",))
    expect(m["paragraph"][-1], ("this.block", "f", "default"))
    expect(m["block"][0], ("=", "this.inlineClosed", False))
    pending, consume = m["block"][-1]["inner"]
    expect(pending, ("this.itemPending",))
    expect(consume["inner"][-1], ("=", "owner.pending", False))
    def case(name, key):
        sw = m[name][0]
        expect(sw["inner"][0], "type")
        return unique(node["inner"][1] for node in sw["inner"][1]["inner"] if
                      node["kind"] == "CaseStmt" and expr(node["inner"][0]["inner"][0]) == key)
    expect(case("enter","MD_BLOCK_LI")["inner"][2], ("=", "owner.pending", True))
    enter = case("enter","MD_BLOCK_CODE")["inner"]
    expect(enter[-4], ("this.block","f","font"))
    expect(enter[-3], ("=", "this.literalCode", True))
    expect(case("leave","MD_BLOCK_CODE"), ("=", "this.literalCode", ("=", "this.codeBreak", False)))
    expect(case("leave","MD_BLOCK_LI"), ("this.ensureItem",))
    expect(m["leave"][-1], ("=", "this.inlineClosed", ("!=", "type", "MD_BLOCK_TABLE")))
    return f"""Definition needsParagraph (pending closed noList table html code : bool) :=
  {condition}.
"""


def extract_container_scope():
    verify_helpers(helpers())
    verify_scan(methods("document/sourceformat.cpp","SourceFormat::InlineContext",
                        {"scan":1,"scanWithParents":2,"tableContinuation":1,"allowsMarkup":1}))
    gate = reader(methods("document/markdownreader.cpp","Markdown::(anonymous namespace)::Reader",
                          {"leave":1,"text":2,"open":2,"ensureInlineOwner":0,
                           "block":2,"itemPending":0,"paragraph":0,"enter":2}))
    return """From Corelib Require Import Lists.ListDef.
Require Import EditRender FenceProgram.
Set Implicit Arguments.

Definition horizontal c := orb (Nat.eqb c 32) (Nat.eqb c 9).
Fixpoint countSpaces fuel (s:Text) :=
  match fuel,s with
  | S n, x::xs=>if Nat.eqb x 32 then S (countSpaces n xs) else 0
  | _,_=>0
  end.
Definition deep s spare := Nat.leb 4 (spare+countSpaces 4 s).
Definition nextColumn col ch :=
  if Nat.eqb ch 9 then col+4-Nat.modulo col 4 else col+1.
Fixpoint contentColumn width markerEnd (s:Text) :=
  match s with
  | []=>if Nat.eqb width markerEnd then S markerEnd else width
  | x::xs=>let w:=nextColumn width x in
      contentColumn w (if horizontal x then markerEnd else w) xs
  end.

(* The anchored quote and list grammars. Counts include the marker,
   but a leading run of at most three spaces is passed separately. *)
Definition quoteLength (s:Text) :=
  let n:=countSpaces 3 s in
  match skipn n s with
  | 62::x::_=>S (n+(if horizontal x then 1 else 0))
  | 62::[]=>S n
  | _=>0
  end.
Fixpoint whitespace (tabs:bool) (s:Text) :=
  match s with
  | []=>0
  | x::xs=>if (if tabs then Nat.eqb x 9 else horizontal x)
           then S (whitespace tabs xs) else 0
  end.
Fixpoint decimalHead fuel (s:Text) :=
  match fuel,s with
  | S n,x::xs=>if andb (Nat.leb 48 x) (Nat.leb x 57) then S (decimalHead n xs) else 0
  | _,_=>0
  end.
Definition markLength (s:Text) :=
  match s with
  | 45::_ | 43::_ | 42::_=>1
  | _=>let n:=decimalHead 9 s in
       if Nat.eqb n 0 then 0 else
       match skipn n s with 46::_ | 41::_=>S n | _=>0 end
  end.
Definition listLength s :=
  let tabs:=whitespace true s in
  let w:=markLength (skipn tabs s) in
  if Nat.eqb w 0 then 0 else
  let n:=tabs+w in
  match skipn n s with
  | []=>n
  | rest=>match whitespace false rest with 0=>0 | S k=>n+S k end
  end.

Record Position := pos {pendingText:Text; column:nat; spare:nat}.
Definition quote (q:Position) :=
  let s:=pendingText q in
  if deep s (spare q) then None else
  match quoteLength s with 0=>None | S n=>Some (pos (skipn (S n) s) 0 0) end.
Fixpoint indentItem base width col (s:Text) :=
  match s with
  | []=>Some (pos [] (base+width) (col-width))
  | x::xs=>if Nat.ltb col width then
      if horizontal x then indentItem base width (nextColumn (base+col) x-base) xs
      else None
    else Some (pos s (base+width) (col-width))
  end.
Definition follow width q :=
  match width with
  | 0=>quote q
  | S _=>indentItem (column q) width (spare q) (pendingText q)
  end.
Record Descent := descended {kept:list nat; position:Position; complete:bool}.
Fixpoint stay (parents:list nat) q :=
  match parents with
  | []=>descended [] q true
  | width::ws=>
    match follow width q with
    | None=>descended [] q false
    | Some p=>let r:=stay ws p in descended (width::kept r) (position r) (complete r)
    end
  end.
Definition child q :=
  match quote q with
  | Some p=>Some (0,p)
  | None=>
    let s:=pendingText q in
    let n:=countSpaces 3 s in
    let rest:=skipn n s in
    match listLength rest with
    | 0=>None
    | S w=>let base:=column q in
           let start:=base+spare q+n in
           let after:=contentColumn start start (firstn (S w) rest) in
           Some (after-base,pos (skipn (n+S w) s) after 0)
    end
  end.
Fixpoint descend fuel q :=
  match fuel with
  | 0=>([],q)
  | S k=>match child q with
    | None=>([],q)
    | Some (step,p)=>let '(added,z):=descend k p in (step::added,z)
    end
  end.
Inductive Kind := Prose | Open | Payload | Close.
Record Context := context {parents:list nat; active:option Marker; openingIndent:nat}.
Record Observation := view {kind:Kind; body:Position; next:Context}.
Definition beginScope := context [] None 0.
Definition token q := if deep (pendingText q) (spare q) then None else readFence (pendingText q).
Definition insideScope parents owner indent q :=
  let left:=snd (consume (Some owner) (token q)) in
  view (match left with Some _=>Payload | None=>Close end) q (context parents left indent).
Definition freshScope parents indent q :=
  let '(added,last):=descend (length (pendingText q)) q in
  let path:=parents++added in
  match token last with
  | Some m=>view Open last (context path (Some m) (spare last + countSpaces 3 (pendingText last)))
  | None=>view Prose last (context path None indent)
  end.
Definition scan ctx s :=
  let r:=stay (parents ctx) (pos s 0 0) in
  match (if complete r then active ctx else None) with
  | Some owner=>insideScope (kept r) owner (openingIndent ctx) (position r)
  | None=>freshScope (kept r) (openingIndent ctx) (position r)
  end.
Definition prefixLength (s:Text) obs := length s-length (pendingText (body obs)).
Definition markup o := match kind o with Prose=>true | _=>false end.
Fixpoint pipeIn (s:Text) :=
  match s with []=>false | x::xs=>orb (Nat.eqb x 124) (pipeIn xs) end.
Definition allowGrid p :=
  andb (negb (deep (pendingText p) (spare p)))
       (match pendingText p with 9::_=>false | _=>true end).
Definition tableContinuation ctx line :=
  let retained:=stay (parents ctx) (pos line 0 0) in
  let parsed:=scan ctx line in
  andb (pipeIn line)
    (andb (andb (andb (Nat.eqb (length (kept retained)) (length (parents ctx)))
       (markup parsed)) (Nat.eqb (length (parents (next parsed))) (length (parents ctx))))
       (allowGrid (body parsed))).
Definition tablePayload (trimmed:Text) :=
  match trimmed with 124::_=>trimmed
  | _=>skipn (prefixLength trimmed (scan beginScope trimmed)) trimmed end.
""" + gate
