"""Derive the successful string assembly program from RangeBuilder's Clang AST.

This importer is intentionally partial. Only the straight-line control flow
below is accepted. A receiver or callee change must not silently turn into an
assumption. Qt value operations (QStringView slices and QString appends) use
their specified value semantics. The returned terms are checked in NativeEdit.v.
"""
import json
from pathlib import Path
import shlex
import subprocess

ROOT = Path(__file__).resolve().parents[1]
# Match the release build, including Qt overloads selected before C++20
# introduced rewritten comparison candidates. Shared by every AST importer.
CLANG = ("clang++", "-std=gnu++17", "-DNDEBUG", "-DQT_NO_DEBUG")
SUGAR = {"ExprWithCleanups", "MaterializeTemporaryExpr", "CXXBindTemporaryExpr", "ParenExpr"}


def checked(test, detail):
    if not test:
        raise ValueError(f"Unmodelled C++ in the imported function: {detail}")


def declaration(qualified, complete=False):
    flags = shlex.split(subprocess.check_output(["pkg-config", "--cflags", "Qt6Widgets"], text=True))
    raw = subprocess.check_output([
        *CLANG, "-fsyntax-only", "-x", "c++", "-I", str(ROOT/"src"),
        *flags, "-Xclang", "-ast-dump=json", "-Xclang", "-ast-dump-filter=" + qualified,
        "-"], input='#include "document/edit.h"\n', text=True)
    while raw.strip():
        raw = raw.lstrip()
        node, end = json.JSONDecoder().raw_decode(raw)
        if not complete or node.get("completeDefinition"):
            return node
        raw = raw[end:]
    raise ValueError(qualified)


def methods():
    template = declaration("SourceEdit::RangeBuilder")
    record, = [n for n in template["inner"] if n["kind"] == "CXXRecordDecl"]
    checked(record["name"] == "RangeBuilder", record["name"])
    return {m["name"]: next(x for x in m["inner"] if x["kind"] == "CompoundStmt")
            for m in record["inner"] if m["kind"] == "CXXMethodDecl" and
            m["name"] in ("replace", "boundary", "commit", "appendExact")}


def strip(node):
    while node["kind"] in SUGAR or node["kind"] in ("ImplicitCastExpr", "CXXConstructExpr"):
        if node["kind"] == "ImplicitCastExpr":
            checked(node["castKind"] in ("LValueToRValue", "NoOp", "IntegralCast", "IntegralToBoolean",
                                         "FunctionToPointerDecay", "BuiltinFnToFnPtr", "NullToPointer"), node["castKind"])
        if node["kind"] == "CXXConstructExpr":
            checked(node["type"]["qualType"] in ("QStringView", "QChar", "const QChar", "QString"), node["type"])
        node, = node["inner"]
    return node


def name(node):
    node = strip(node)
    if node["kind"] == "DeclRefExpr":
        return node["referencedDecl"]["name"]
    if node["kind"] in ("MemberExpr", "UnresolvedLookupExpr"):
        if node["kind"] == "MemberExpr":
            checked(node["inner"][0]["kind"] == "CXXThisExpr", node["name"])
        return node["name"]
    raise ValueError(node["kind"])


def call(node):
    n = strip(node)
    checked(n["kind"] in ("CallExpr", "CXXMemberCallExpr", "CXXOperatorCallExpr"), n["kind"])
    fun, *args = n["inner"]
    if n["kind"] == "CXXMemberCallExpr":
        checked(fun["kind"] == "MemberExpr", fun["kind"])
        return fun["name"], fun["inner"] + args
    return name(fun), args


def term(node):
    n = strip(node)
    kind = n["kind"]
    if kind == "CXXFunctionalCastExpr" and n["type"]["qualType"] == "int":
        return term(n["inner"][0])
    if kind == "MemberExpr" and n["name"] in ("first", "last"):
        checked(name(n["inner"][0]) == "grant", "source grant")
        return {"first": "a", "last": "b"}[n["name"]]
    if kind in ("DeclRefExpr", "MemberExpr"):
        word = name(n)
        if word in {"before", "after", "pos", "removed", "added", "take", "put", "copied", "value"}:
            return word
        return {"original": "src", "s": "src", "i": "i", "cursor": "cursor",
                "start": "at_", "length": "count", "replacement": "value"}[word]
    if kind in ("IntegerLiteral", "CharacterLiteral"):
        return str(int(n["value"]))
    if kind == "UnaryOperator":
        checked(n["opcode"] == "!", n["opcode"])
        return "(negb " + term(n["inner"][0]) + ")"
    if kind == "BinaryOperator":
        l, r = n["inner"]
        if n["opcode"] == ">":
            return f"(Nat.ltb {term(r)} {term(l)})"
        if n["opcode"] == "!=":
            return f"(negb (Nat.eqb {term(l)} {term(r)}))"
        op = {"&&": "andb", "||": "orb", "==": "Nat.eqb", "+": "Nat.add", "-": "Nat.sub"}[n["opcode"]]
        return f"({op} {term(l)} {term(r)})"
    fn, params = call(n)
    args = [term(p) for p in params]
    if fn == "sliced":
        if len(args) == 2:
            return f"(skipn {args[1]} {args[0]})"
        src, start, size = args
        return f"(firstn {size} (skipn {start} {src}))"
    known = {"operator[]": "get", "operator==": "Nat.eqb", "size": "length",
             "isHighSurrogate": "high", "isLowSurrogate": "low", "permits": "permits",
             "intactBoundary": "intactBoundary", "boundary": "seam",
             "noticeFits": "noticeFits", "noticeUnits": "noticeUnits"}
    return "(" + " ".join([known[fn]] + args) + ")"


def disjuncts(node):
    node = strip(node)
    if node.get("opcode") == "||":
        l, r = node["inner"]
        return disjuncts(l) + disjuncts(r)
    return [node]


def negative(n, field):
    a, b = n["inner"]
    checked(n["opcode"] == "<" and name(a) == field and term(b) == "0", field)


def assignment(n):
    checked(n["kind"] == "BinaryOperator" and n["opcode"] == "=" and
            name(n["inner"][0]) == "cursor", "cursor assignment")
    return n["inner"][1]


def poisoned(stmt):
    val = strip(assignment(stmt))
    checked(val.get("opcode") == "-" and term(val["inner"][0]) == "1", "terminal cursor")


def append(block):
    node = strip(block)
    checked(node.get("opcode") == "!", "append guard")
    fn, args = call(node["inner"][0])
    checked(fn == "appendExact" and len(args) in (1, 2), fn)
    if len(args) == 2:
        # The version argument selects shared storage only. Require a pure
        # condition and a choice between the version pointer and nullptr.
        cond = strip(args[1])
        checked(cond["kind"] == "ConditionalOperator", "shared version")
        guard, yes, no = cond["inner"]
        term(guard)
        checked(name(yes) == "version" and strip(no)["kind"] == "CXXNullPtrLiteralExpr", "version")
    return term(args[0])


def returned(stmt, value):
    checked(stmt["kind"] == "ReturnStmt" and stmt["inner"][0]["kind"] == "CXXBoolLiteralExpr"
            and stmt["inner"][0]["value"] is value, "boolean return")


def branch(stmt):
    checked(stmt["kind"] == "IfStmt", "if")
    condition, action = stmt["inner"]
    return disjuncts(condition), action


def extent_program():
    method = declaration("SourceEdit::InputRange::editableExtent")
    params = ["before", "after", "pos", "removed", "added"]
    *args, body = method["inner"]
    checked([p["name"] for p in args] == params, "notification parameters")
    head, take, put, tail, set_removed, set_added, ok = body["inner"]
    guards, fail = branch(head)
    returned(fail, False)
    negative(guards[0], "pos")
    negative(guards[3], "removed")
    negative(guards[4], "added")
    # The first two bounds also reject negative old/new sizes: pos >= 0.
    checked([term(g) for g in guards[1:3]] ==
            ["(Nat.ltb before pos)", "(Nat.ltb after pos)"], "unchecked native offset")
    expressions = [f"if {term(g)} then None else" for g in guards[1:3] + guards[5:]]
    for stmt in (take, put):
        decl, = stmt["inner"]
        cast, = decl["inner"]
        checked(cast["kind"] == "CXXFunctionalCastExpr" and cast["type"]["qualType"] == "int",
                "extent cast")
        expr, = cast["inner"]
        checked(call(expr)[0] == "noticeUnits", "uncapped conversion")
        expressions.append(f'let {decl["name"]} := {term(expr)} in')
    tests, fail = branch(tail)
    returned(fail, False)
    expressions.extend(f"if {term(t)} then None else" for t in tests)
    for stmt in (set_removed, set_added):
        checked(stmt.get("opcode") == "=", "notification assignment")
        variable, value = stmt["inner"]
        expressions.append(f"let {name(variable)} := {term(value)} in")
    returned(ok, True)
    code = "\n      ".join(expressions)
    return f"""
Definition nativeExtent (oldSize newSize at_ take_ put_:option nat) : option (nat*nat) :=
  match oldSize,newSize,at_,take_,put_ with
  | Some before,Some after,Some pos,Some removed,Some added =>
      {code}
      Some (removed,added)
  | _,_,_,_,_ => None
  end.
"""


def gap_program():
    record = declaration("SourceEdit::GapWriter", complete=True)
    def statements(method):
        decl, = [n for n in record["inner"]
                 if n["kind"] == "CXXMethodDecl" and n["name"] == method]
        block, = [s for s in decl["inner"] if s["kind"] == "CompoundStmt"]
        return block["inner"]

    def emit(stmt):
        fn, args = call(stmt)
        checked(fn == "operator+=" and name(args[0]) == "output", "owned output append")
        return term(args[1])

    def writes_output(n):
        if n.get("kind") == "MemberExpr" and n["name"] in {"output", "copied"}:
            return True
        return any(writes_output(child) for child in n.get("inner", []))

    keep, offset, payload, move, *storage = statements("append")
    local, = offset["inner"]
    cast, = local["inner"]
    fn, args = call(cast["inner"][0])
    checked(fn == "size" and name(args[0]) == "output", "piece origin")
    checked(move["opcode"] == "=" and name(move["inner"][0]) == "copied", "copy frontier")
    checked(not any(writes_output(s) for s in storage), "storage must not author output")
    tail, ret = statements("finish")
    fn, args = call(ret["inner"][0])
    checked(fn == "move" and name(args[0]) == "output", "gap result")
    return f"""
Definition nativeGap (src:Text) (copied a b:nat) (out value:Text) :=
  ({term(move["inner"][1])}, (out ++ {emit(keep)}) ++ {emit(payload)}).
Definition nativeFinish (src:Text) (copied:nat) (out:Text) := out ++ {emit(tail)}.
"""


def extract_program():
    f = methods()
    bounds, ret = f["boundary"]["inner"]
    tests, fail = branch(bounds)
    first, last = tests
    negative(first, "i")
    returned(fail, False)
    checked(ret["kind"] == "ReturnStmt", "boundary")
    seam = f'if {term(last)} then false else {term(ret["inner"][0])}'
    reject, write, advance, ok = f["replace"]["inner"]
    bad, poison = branch(reject)
    for n, field in zip(bad[:3], ["cursor", "start", "length"], strict=True):
        negative(n, field)
    invalidate, fail = poison["inner"]
    poisoned(invalidate)
    returned(fail, False)
    checks = [term(e) for e in bad[3:]]
    writes, fail = branch(write)
    returned(fail, False)
    emitted = " ++ ".join(append(n) for n in writes)
    next_cursor = term(assignment(advance))
    returned(ok, True)
    guard, stop, ret = f["commit"]["inner"]
    terms, empty = branch(guard)
    negative(terms[0], "cursor")
    suffix = " ++ ".join(append(n) for n in terms[1:])
    checked(empty["kind"] == "ReturnStmt" and strip(empty["inner"][0])["kind"] == "InitListExpr",
            "failed commit")
    poisoned(stop)
    move, args = call(ret["inner"][0])
    checked(move == "move" and [name(x) for x in args] == ["result"], "output")
    tests = "\n      ".join("if " + cond + " then None else" for cond in checks)
    return f"""From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel.
Definition get (s:Text) (i:nat) :=
  match skipn i s with nil => 0 | x::_ => x end.
Definition high i := andb (Nat.leb 55296 i) (Nat.ltb i 56320).
Definition low i := andb (Nat.leb 56320 i) (Nat.ltb i 57344).
Definition seam (src:Text) (i:nat) : bool := {seam}.
Definition Accumulator := option (nat * Text).
Definition nativeReplace (src:Text) (acc:Accumulator)
    (start removed:option nat) (value:Text) : Accumulator :=
  match acc,start,removed with
  | Some (cursor,out),Some at_,Some count =>
      {tests}
      Some ({next_cursor},out ++ {emitted})
  | _,_,_ => None
  end.
Definition nativeCommit (src:Text) (acc:Accumulator) : option Text :=
  match acc with
  | None => None
  | Some (cursor,out) => Some (out ++ {suffix})
  end.
""" + extent_program() + gap_program()
