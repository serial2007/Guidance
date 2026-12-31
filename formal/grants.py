"""Extract Edit's frontiers, literal proposal and recovery write path.

The source builder and the piece index are different projections of one
authorized replacement. The geometry and semantic facts used to issue
those grants are not inferred by this importer.
"""
if __package__:
    from .native import checked, declaration
    from .viewport import expr, unique
else:
    from native import checked, declaration
    from viewport import expr, unique


def statements(f, name):
    fn = unique(x for x in f["inner"] if x.get("name") == name)
    if fn["kind"] == "FunctionTemplateDecl":
        fn = unique(x for x in fn["inner"] if x["kind"] == "CXXMethodDecl")
    return unique(x for x in fn["inner"] if x["kind"] == "CompoundStmt")["inner"]


def result(stmt):
    checked(stmt["kind"] == "ReturnStmt", "function return")
    return expr(stmt["inner"][0])


def var(stmt, key):
    local, = stmt["inner"]
    checked(local["name"] == key, key)
    return local["inner"][0]


def guard(stmt, ret=False):
    condition, done = stmt["inner"]
    checked(stmt["kind"] == "IfStmt" and result(done) == ret, "branch return")
    return expr(condition)


def literal(edit):
    repeated, mark, identical, missing, multi, one, other = statements(edit, "stageProposal")
    invalidate = ("=", "this.valid", False)
    checked(guard(repeated, invalidate) == ("||","this.staged",
            ("&&",(">=","this.rawLength","0"),("!=",("proposal.size",),"this.rawLength"))) and expr(mark) == ("=", "this.staged", True)
            and guard(identical, "this.valid") == ("&&", ("!", "version"),
                ("operator==", "proposal", ("this.read",))) and
            guard(missing, invalidate) == ("||", ("!", "this.valid"), ("this.grants.isEmpty",)),
            "proposal preconditions")
    checked(guard(multi, ("this.stageRanges", "proposal", "this.rawRanges")) ==
            (">", ("this.rawRanges.size",), "1") and result(other) ==
            ("this.stageRanges", "proposal", ("changes", ("this.read",), "proposal")),
            "all multiple replacements use the same traversal")
    condition, block = one["inner"]
    pair, limit, size, snapshots, outside, returned = block["inner"]
    fields, = pair["inner"]
    checked(expr(condition) == ("==", ("this.grants.size",), "1")
            and fields["kind"] == "DecompositionDecl" and expr(fields["inner"][0]) == ("this.grants.front",)
            and [n["name"] for n in fields["inner"][1:]] == ["first","last"], "single grant")
    old_size = ((("this.read",),"size"),)
    checked(guard(limit, invalidate) == (">", "last", old_size)
            and expr(var(size, "tail")) == ("-",old_size,"last")
            and [(n["name"],expr(n["inner"][0])) for n in snapshots["inner"]]
            == [("old", ("this.read",)), ("next", "proposal")], "tail coordinate")
    checked(guard(outside, invalidate) == ("||", ("||", ("<", ("next.size",), ("+", "first", "tail")),
                ("operator!=", ("old.first", "first"), ("next.first", "first"))),
                ("operator!=", ("old.last", "tail"), ("next.last", "tail"))) and
            result(returned) == ("this.replace", "first", ("-", "last", "first"),
                ("next.sliced", "first", ("-", ("-", ("next.size",), "first"), "tail")), "version"),
            "only the middle of a proposal may reach replace")


def gaps(edit):
    writer = declaration("SourceEdit::GapWriter", complete=True)
    valid, removed, base, admit, old, part, store, ok = statements(writer, "append")
    checked(guard(valid) == ("||", ("||", ("<", "grant.first", "0"), ("<", "grant.last", "grant.first")),
            (">", "grant.last", ("this.original.size",))) and
            expr(var(removed, "removed")) == ("-", "grant.last", "grant.first") and
            expr(var(base, "base")) == ("-", ("this.pieces.size",),
                ("-", ("this.original.size",), "grant.first")), "private piece coordinates")
    checked(guard(admit) == ("||", ("!", ("spliceable", ("this.pieces.size",), "base", "removed",
            ("value.size",), ("max",))), ("!", ("this.builder.replace", "grant.first", "removed",
            "value", "default"))) and result(ok) is True, "gap must use the checked builder")
    checked(expr(var(old,"old")) == ("this.original.sliced","grant.first","removed")
            and expr(var(part,"part")) == ("middle","old","value"), "storage-only trim")
    test, writes = store["inner"]
    offset, inserted, splice, receipt = writes["inner"]
    checked(expr(test) == ("||", "part.removed", "part.added")
            and expr(var(offset,"at")) == ("construct","int",("+","base","part.after"))
            and expr(var(inserted,"insert")) == ("value.mid","part.after","part.added")
            and expr(splice) == ("this.pieces.splice","at",("construct","int","part.removed"),"insert") and
            expr(receipt) == ("this.changes.append",("fields",("construct","int",("+","grant.first",
                "part.before")),("construct","int","part.removed"),"at",("construct","int","part.added"))),
            "storage trim and receipt")
    assertion, inputs, transaction, prepare, output, loop, stage, finish = statements(edit,"publishGaps")
    checked(assertion["inner"][0]["kind"] == "StaticAssertDecl" and
            expr(var(inputs, "inputs")) == ("defaultValue", "QList<Input>") and
            list(map(expr, var(transaction,"edit")["inner"])) ==
                ["document", "origins", "size", "map", ("&", "inputs")] and
            expr(prepare) == ("edit.prepareSpelling",) and list(map(expr,var(output,"writer")["inner"])) ==
            [("edit.read",), "edit.spelling", "edit.applied", "edit.builder"], "one source builder")
    pre, payload, record = loop["inner"][-1]["inner"]
    checked(loop["kind"] == "CXXForRangeStmt" and
            expr(loop["inner"][1]["inner"][0]["inner"][0]) == ("as_const","inputs") and
            guard(pre) == ("!", ("edit.current", True)) and
            expr(var(payload,"value")) == ("if", ("input.annotation.operator bool",),
                (("operator->","input.annotation"),"source"), ("spell","input")) and
            guard(record) == ("!", ("writer.append", "input.grant", "value")) and
            expr(stage) == ("=", "edit.staged", True) and
            result(finish) == ((("move","edit"),"commit"),("move","rich")), "ordered gap publication")


def extract_grants(edit):
    literal(edit)
    gaps(edit)
    loop, checks, *_ = statements(edit, "replace")
    test, advance = map(expr, loop["inner"])
    grant = ("this.grants.at","this.index")
    checked(loop["kind"] == "WhileStmt" and test == ("&&", ("<", "this.index", ("this.grants.size",)),
            ("||", ("<", (grant,"last"),"pos"), ("&&", (">","count","0"), ("==",(grant,"last"),"pos"))))
            and advance == ("++", "this.index"), "moving grant frontier")
    checked(guard(checks, ("=", "this.valid",False)) == ("||", ("||",
            ("||", ("!", "this.valid"), (">=", "this.index", ("this.grants.size",))),
            ("!", ((grant,"permits"), "pos", "count"))),
            ("!", ("this.builder.replace","pos","count","value","version"))),
            "grant validation before replacement")
    return """From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Native Operations IndexedRows.
Definition passed g a n :=
  orb (Nat.ltb (hi g) a) (andb (Nat.ltb 0 n) (Nat.eqb (hi g) a)).
Fixpoint seekGrant gs a n :=
  match gs with
  | []=>[]
  | g::rest=> if passed g a n then seekGrant rest a n else gs
  end.
Definition within gs a n :=
  match seekGrant gs a n with
  | []=>false
  | g::_=>permits (lo g) (hi g) a n
  end.
Definition proposeOne (s v:Text) first last :=
  if Nat.ltb (length s) last then None else
  let tail:=length s-last in
  if Nat.ltb (length v) (first+tail) then None else
  if sameText (firstn first s) (firstn first v) then
    if sameText (skipn (length s-tail) s) (skipn (length v-tail) v) then
      let n:=last-first in
      if within [grant first last] first n then
        nativeCommit s (nativeReplace s (Some (0,[])) (Some first) (Some n)
                        (selected v first (length v-first-tail)))
      else None
    else None
  else None.
"""


def extract_origins(edit):
    ctor = unique(f for f in edit["inner"] if f["kind"]=="CXXConstructorDecl"
                  and "Origins" in f["type"]["qualType"])
    code = unique(c for c in ctor["inner"] if c["kind"]=="CompoundStmt")["inner"]
    source, before, verify, raw, _, _, _, _, _, _, initial, closure, visit, final, _ = code
    direct = ("&&", ("!", "map"), ("!", "recovery"))

    def invalid(n):
        test, stop = n["inner"]
        mark, result = stop["inner"]
        checked(expr(mark) == ("=", "this.valid",False) and result["kind"]=="ReturnStmt"
                and not result.get("inner"), "retire invalid plan")
        return expr(test)

    checked(expr(var(source,"source")) == ("this.read",) and expr(var(before,"before")) == "origins.text"
            and invalid(verify) == ("||", ("<","currentLength","0"),
                ("&&",direct,("operator!=","before","source"))) and
            tuple(map(expr,raw["inner"])) == (direct,("=","this.rawLength","currentLength")),
            "source identity and expected length")
    checked([(v["name"],expr(v["inner"][0])) for v in initial["inner"]] == [("x","0"),("y","0")],
            "initial cursor coordinates")
    fn = var(closure,"authorize")
    skip, issue, left, lcut, first, last, right, rcut, fcut, zcut, *_ = fn["inner"][-1]["inner"]
    checked(expr(var(left, "left")) == ("if", "x", ("operator()", "locate", ("-", "x", "1")), ("-", "1"))
            and expr(var(right, "right")) == ("if", ("<", "end", ("before.size",)),
                ("operator()", "locate", "end"), ("construct", "int", ("source.size",))),
            "anchors for retained neighbours")
    checked(expr(var(first,"first"))==("if",("&&","recovery",("<","x",("before.size",))),
            ("operator()","locate","x"),("-","1")) and
            expr(var(last,"last"))==("if",("&&","recovery",(">","end","x")),
            ("operator()","locate",("-","end","1")),("-","1")), "selected anchors")
    for cut, name, side in ((lcut, "left", "last"), (rcut, "right", "first"),
                            (fcut, "first", "first"), (zcut, "last", "last")):
        predicate, update = cut["inner"]
        checked(expr(predicate) == ("&&", "map", (">=", name, "0")) and
                expr(update) == ("=", name, (("map.token", name), side)),
                "exact edge of the selected or retained source spelling")
    same, nothing = skip["inner"]
    checked(expr(same) == ("&&", ("==","x","end"), ("==","y","newEnd")) and
            nothing["kind"]=="ReturnStmt" and not nothing.get("inner"), "zero-length change")
    cond, grant = issue["inner"]
    append, delta, done = grant["inner"]
    checked(expr(cond) == (">=","this.rawLength","0") and expr(append) ==
            ("this.grants.append", ("fields","x","end")) and expr(delta) ==
            ("this.rawRanges.append", ("fields","x",("-","end","x"),"y",("-","newEnd","y")))
            and done["kind"]=="ReturnStmt", "exact gap and grant")
    it, empty, test, step, iteration = visit["inner"]
    checked(expr(var(it,"it")) == ("origins.runs.begin",) and not empty and
            tuple(map(expr,test["inner"][:2]))==("operator!=","it") and
            test["inner"][2]["kind"]=="CXXNullPtrLiteralExpr" and
            expr(step)==("operator++","it"), "in-order retained runs")
    run, check, record, hidden, x, y = iteration["inner"]
    checked(expr(var(run,"run")) == ("operator*","it") and invalid(check) ==
            ("||", ("!",("permits","x",("before.size",),"run.original","run.length")),
                   ("!",("permits","y","currentLength","run.start","run.length"))),
            "both retained extents")
    checked(expr(record)==("operator()","authorize","run.original","run.start")
            and expr(hidden["inner"][0]) == ("&&","recovery","map") and
            expr(x)==("=","x",("+","run.original","run.length")) and
            expr(y)==("=","y",("+","run.start","run.length")) and
            expr(final)==("operator()","authorize",("before.size",),"currentLength"),"advance and tail")
    return """From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations IndexedRows.
Record Retained := run { original:nat; destination:nat; width:nat }.
Definition issueGap x y a b tail :=
  if andb (Nat.eqb x a) (Nat.eqb y b) then tail else grant x a::tail.
Fixpoint gaps n m x y runs : option (list Grant) :=
  match runs with
  | [] => if andb (Nat.leb x n) (Nat.leb y m)
          then Some (issueGap x y n m []) else None
  | run a b k::more =>
    if andb (permits x n a k) (permits y m b k) then
      match gaps n m (a+k) (b+k) more with
      | Some rest=>Some (issueGap x y a b rest)
      | None=>None end
    else None
  end.
Definition rawGrants src basis (target:Text) size runs :=
  match size with
  | None=>None
  | Some m=>if sameText basis src then
              if Nat.eqb (length target) m then gaps (length basis) m 0 0 runs else None
             else None
  end.
"""
