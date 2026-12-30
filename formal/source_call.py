"""Extract the storage guard, assembly dispatch and frozen draft reader.

The source interval and its grant are already extracted by commands.py
and grants.py. Here we also follow the regular (non-Version) call into
PieceText::replace. A request for reconcileOwners is a separate outcome.
No fallback is substituted for the metadata implementation.
"""
import json

if __package__:
    from .frames import methods, init, expect, early, returned, arrow
    from .grants import statements
    from .native import checked, declaration
    from .pieces import definition
    from .viewport import expr, strip, lower, unique
else:
    from frames import methods, init, expect, early, returned, arrow
    from grants import statements
    from native import checked, declaration
    from pieces import definition
    from viewport import expr, strip, lower, unique


def storage(edit, boundary, replace, splice):
    stage, = statements(edit, "stage")
    call, = stage["inner"]
    callee, candidate, version = strip(call)["inner"]
    checked(stage["kind"] == "ReturnStmt" and expr(callee) == "this.stageProposal" and
            expr(candidate) == "proposal" and strip(version)["kind"] == "CXXNullPtrLiteralExpr",
            "ordinary proposal without a history version")
    _, _, select, receipt, advance, result = statements(edit, "replace")
    test, _, normal = select["inner"]
    expect(test, "version")
    prepare, put = normal["inner"]
    expect(prepare, ("this.prepareSpelling",))
    checked(early(put, ("=", "this.valid", False)) == ("!", ("this.spelling.replace",
            ("construct", "int", ("+", "pos", "this.shift")), ("construct", "int", "count"),
            ("value.toString",))), "failed spelling prevents publication")
    expect(receipt, ("this.applied.append", ("fields", ("construct", "int", "pos"),
           ("construct", "int", "count"), ("construct", "int", ("+", "pos", "this.shift")),
           ("construct", "int", ("value.size",)))))
    expect(advance, ("+=", "this.shift", ("-", ("value.size",), "count")))
    returned(result, True)

    edge, lookup, left, high, line = boundary
    checked(early(edge, True) == ("||", ("!", "at"), ("==", "at", "this.length")),
            "both external boundaries")
    find, assertion, read = init(lookup, "unit")["inner"][-1]["inner"]
    expect(init(find, "r"), ("lookup", "this.pieces.root", "i"))
    checked(assertion["kind"] == "CXXStaticCastExpr" and
            expr(unique(assertion["inner"])) == ("&&", False, ("r.operator bool",)),
            "release lookup assertion")
    backing = ("if", (arrow("r", "retained"),), ("this.basis.get",), arrow("r", "buffer"))
    returned(read, ((backing, "at"), ("+", (arrow("r", "offset"),), ("-", "i", arrow("r", "start")))))
    expect(init(left, "a"), ("operator()", "unit", ("-", "at", "1")))
    right = ("operator()", "unit", "at")
    checked(early(high, ("!", ((right, "isLowSurrogate"),))) == ("a.isHighSurrogate",),
            "surrogate boundary")
    returned(line, ("||", ("operator!=", "a", "13"), ("operator!=", right, "10")))

    invalid, apply, success = replace
    size = "this.length"
    guard = lower(early(invalid, False), {
        ("||", ("<", "at", "0"), ("<", "removed", "0")): "false",
        (">", "at", size): "(Nat.ltb (length old) p)",
        (">", "removed", ("-", size, "at")): "(Nat.ltb (length old-p) n)",
        (">", ("value.size",), ("-", ("max",), ("-", size, "removed"))):
            "(Nat.ltb (capacity-(length old-n)) (length v))",
        ("this.boundary", "at"): "(pieceBoundary old p)",
        "removed": "(negb (Nat.eqb n 0))",
        ("this.boundary", ("+", "at", "removed")): "(pieceBoundary old (p+n))",
        ("value.isValidUtf16",): "(scalarInput v)",
    })
    expect(apply, ("this.splice", "at", "removed", ("move", "value")))
    returned(success, True)
    next_size, update, length, assertion = splice
    expect(init(next_size, "next"), ("+", ("-", size, "removed"), ("construct", "int", ("value.size",))))
    expect(update, ("this.pieces.replace", "at", "removed", ("move", "value")))
    expect(length, ("=", size, "next"))
    check, = assertion["inner"]
    checked(check["opcode"] == "&&" and expr(check["inner"][0]) is False,
            "release coverage assertion")
    return f"""Definition pieceBoundary (old:Text) i :=
  if orb (Nat.eqb i 0) (Nat.eqb i (length old)) then true else
  let a:=get old (i-1) in let b:=get old i in
  if high a then negb (low b) else orb (negb (Nat.eqb a 13)) (negb (Nat.eqb b 10)).

Definition pieceAllowed capacity old (at_ count:option nat) (v:Text) :=
  match at_,count with
  | Some p,Some n=>negb {guard}
  | _,_=>false
  end.
"""


def assembly(edit, covers):
    full, = unique(n for n in covers["inner"] if n["kind"] == "CompoundStmt")["inner"]
    check = lower(expr(unique(full["inner"])), {
        ("==", "only.after", "0"): "(Nat.eqb start 0)",
        ("==", "only.added", "size"): "(Nat.eqb added size)"})
    checked(full["kind"] == "ReturnStmt", "coverage test")
    gate, data, direct, repair, finish = statements(edit, "assemble")
    checked(early(gate, ("defaultValue", "std::optional<QString>")) ==
            ("||", ("!", "this.valid"), ("!", "this.staged")), "assembly after staging")
    expect(init(data, "result"), ((("move", "this.builder"), "commit"),))
    shortcut = lower(early(direct, "result"), {
        ("result.operator bool",): "true",
        ("==", ("this.applied.size",), "1"): "(Nat.eqb (length applied) 1)",
        ("coversOutput", ("this.applied.first",), (arrow("result", "size"),)): "entire",
    })
    test, yes = repair["inner"]
    lhs, contains = strip(test)["inner"]
    checked(repair["kind"] == "IfStmt" and strip(test)["opcode"] == "&&" and
            expr(lhs) == ("&&", ("result.operator bool",), ("!", ("this.applied.isEmpty",))),
            "repair only after successful changes")
    member, argument, sensitivity = strip(contains)["inner"]
    expect(member, (("this.read",), "contains"))
    expect(sensitivity, "default")
    literal = strip(unique(strip(argument)["inner"]))
    checked(literal["kind"] == "StringLiteral" and literal["value"] == '"<!--guidance-"',
            "metadata marker")
    marker = "::".join(str(ord(ch)) for ch in json.loads(literal["value"]))
    returned(yes, ("this.reconcileOwners", ("move", ("operator*", "result"))))
    returned(finish, "result")
    return f"""Definition coversOutput start added size := {check}.
Definition ownerMarker : Text := {marker}::nil.
Fixpoint hasOwnerMarker (s:Text) : bool :=
  match s with
  | []=>false
  | _::tail=>if sameText (firstn (length ownerMarker) s) ownerMarker then true
             else hasOwnerMarker tail
  end.

(* Only the decision after successful builder assembly. Each receipt
   supplies its destination offset and inserted length. *)
Definition reconcileRequired old (result:Text) (applied:list (nat*nat)) :=
  let entire:=match applied with
               | (p,k)::_=>coversOutput p k (length result)
               | []=>false end in
  if {shortcut} then false else
  andb (negb (Nat.eqb (length applied) 0)) (hasOwnerMarker old).
"""

def frozen(m):
    state, = m["sameSnapshot"]
    checked(state["kind"] == "ReturnStmt", "snapshot identity test")
    identity = lower(expr(unique(state["inner"])), {
        ("==", ("a.size",), ("b.size",)): "(Nat.eqb aSize bSize)",
        ("==", ("a.constData",), ("b.constData",)): "(Nat.eqb aData bData)",
    })
    origins = arrow("snapshot", "origins")
    total = arrow("snapshot", "size")
    empty = ("defaultValue", "std::optional<QString>")
    null, builder, loop, commit, invalid, output = m["spelling"]
    checked(early(null, empty) == ("!", ("snapshot.operator bool",)), "absent draft")
    expect(init(builder, "builder", "SourceEdit::RangeBuilder<>"), (origins, "text"))
    pre, collection, begin, end, more, step, item, body = loop["inner"]
    checked(loop["kind"] == "CXXForRangeStmt" and not pre, "ordered changes")
    expect(init(collection, "__range1"), arrow("snapshot", "changes"))
    expect(init(begin, "__begin1"), ("__range1.begin",))
    expect(init(end, "__end1"), ("__range1.end",))
    expect(more, ("operator!=", "__begin1", "__end1"))
    expect(step, ("operator++", "__begin1"))
    expect(init(item, "change"), ("operator*", "__begin1"))
    checked(early(body, empty) == ("!", ("builder.replace", "change.first", "change.removed",
            "change.inserted", "default")), "abort on first rejected replacement")
    expect(init(commit, "next"), ((("move", "builder"), "commit"),))
    checked(early(invalid, empty) == ("||", ("!", ("next.operator bool",)),
            ("!=", (arrow("next", "size"),), total)), "verify announced length")
    returned(output, "next")

    gate, spell, failed, start, done = m["publishFrozen"]
    skip = lower(early(gate, False), {
        ("snapshot.operator bool",): "present",
        ("sameSnapshot", ("document.text",), (origins, "text")): "identical",
        ((("document.rich",), "isEmpty"),): "plain",
        ("companion.operator bool",): "paired",
    })
    expect(init(spell, "next"), ("spelling", "snapshot"))
    checked(early(failed, False) == ("!", ("next.operator bool",)), "missing spelling")
    callee, doc, base, length, raw = init(start, "edit")["inner"]
    checked(list(map(expr, (callee, doc, base, length))) == ["begin", "document", origins, total]
            and strip(raw)["kind"] == "CXXNullPtrLiteralExpr", "only retained runs can issue grants")
    returned(done, ("&&", ("edit.stage", ("operator*", "next")),
                    ((("move", "edit"), "commit"), ("companion.value_or", ("rect",)))))
    return f"""Definition sameSnapshot aSize bSize aData bData := {identity}.
Definition acceptsFrozen (present identical plain paired:bool) := negb {skip}.
Definition frozenCompanion (v:option (option string)) :=
  match v with None=>None | Some value=>value end.

Definition FrozenChange := (option nat*option nat*Text)%type.
Fixpoint spellChanges s (changes:list FrozenChange) acc :=
  match changes with
  | []=>nativeCommit s acc
  | (p,n,v)::rest=>
    match nativeReplace s acc p n v with
    | None=>None
    | Some next=>spellChanges s rest (Some next)
    end
  end.
Definition spellFrozen s announced changes :=
  match spellChanges s changes (Some (0,[])),announced with
  | Some result,Some size=>if Nat.eqb (length result) size then Some result else None
  | _,_=>None
  end.
"""


def raw_ranges(edit):
    # Origins already checks the retained-run iteration, the signed
    # extents and the matching Grant. Extract the other list issued in
    # that same branch for the multi-edit traversal of stageProposal.
    ctor = unique(f for f in edit["inner"] if f["kind"] == "CXXConstructorDecl"
                  and "Origins" in f["type"]["qualType"])
    body = unique(c for c in ctor["inner"] if c["kind"] == "CompoundStmt")
    closure = init(body["inner"][11], "authorize")
    skip, raw, *_ = closure["inner"][-1]["inner"]
    unchanged = lower(expr(skip["inner"][0]), {
        ("==", "x", "end"): "(Nat.eqb x a)", ("==", "y", "newEnd"): "(Nat.eqb y b)"})
    direct, issue = raw["inner"]
    expect(direct, (">=", "this.rawLength", "0"))
    grant, delta, _ = issue["inner"]
    expect(grant, ("this.grants.append", ("fields", "x", "end")))
    expect(delta, ("this.rawRanges.append",
           ("fields", "x", ("-", "end", "x"), "y", ("-", "newEnd", "y"))))
    multi = statements(edit, "stageProposal")[4]
    checked(early(multi, ("this.stageRanges", "proposal", "this.rawRanges")) ==
            (">", ("this.rawRanges.size",), "1"), "use the raw ranges in original order")
    return f"""Definition issueDelta x y a b (tail:list Delta) :=
  if {unchanged} then tail else Some (x,y,a-x,b-y)::tail.
Fixpoint rawDeltas n m x y runs :=
  match runs with
  | []=>issueDelta x y n m []
  | run a b k::rest=>issueDelta x y a b (rawDeltas n m (a+k) (b+k) rest)
  end.
"""


def extract_source_call():
    edit = declaration("SourceEdit::Edit", complete=True)
    cover = declaration("SourceEdit::Ownership::coversOutput")
    editor = methods("editor/editor.h", "Editor", {"publishFrozen": 3, "spelling": 1, "sameSnapshot": 2})
    return "\n".join([
        "From Corelib Require Import Lists.ListDef.",
        "Require Import EditRender Native StringEditor IndexedRows Edges Pieces Origins.",
        storage(edit, definition("PieceText::boundary"), definition("PieceText::replace"),
                definition("PieceText::splice")),
        assembly(edit, cover),
        frozen(editor),
        raw_ranges(edit),
    ])
