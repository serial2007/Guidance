"""Translate rank-relative control flow. Explicit ranks are specification data.

The value abstraction is eligibility for one arbitrary marker. The pruning
proof for its aggregation is in Rank.v and IndexedRows.v. Node allocation,
QString ownership and the caller's predicate are outside this translation.
"""
import json
import subprocess
if __package__:
    from .native import CLANG, ROOT, checked, strip
else:
    from native import CLANG, ROOT, checked, strip


def form(node):
    n = strip(node)
    kind = n["kind"]
    if kind == "CXXThisExpr":
        return "this"
    if kind == "DeclRefExpr":
        return n["referencedDecl"]["name"]
    if kind == "UnresolvedLookupExpr":
        return n["name"]
    if kind == "IntegerLiteral":
        return int(n["value"])
    if kind == "CXXNullPtrLiteralExpr":
        return None
    children = tuple(map(form, n.get("inner", ())))
    if kind in ("CXXDependentScopeMemberExpr", "MemberExpr"):
        obj, = children
        return obj + "." + n.get("member", n.get("name"))
    if kind in ("CallExpr", "CXXMemberCallExpr"):
        return children
    if kind in ("UnaryOperator", "BinaryOperator"):
        return (n["opcode"], *children)
    if kind == "VarDecl":
        return ("let", n["name"], *children)
    if kind == "CXXBoolLiteralExpr":
        return str(n["value"])
    checked(kind in ("DeclStmt", "IfStmt", "ReturnStmt", "CompoundStmt", "InitListExpr", "ConditionalOperator",
                     "CXXUnresolvedConstructExpr"), kind)
    return (kind, *children)


def expression(t):
    if type(t) is int:
        return str(t)
    if isinstance(t, str):
        return {"t": "t", "t.left": "l", "t.right": "r", "index": "i", "middle": "mid",
                "t.size": "(nodes t)", "start": "base", "from": "low", "n": "mid",
                "t.total": "(possible t)", "t.value": "b"}[t]
    op, *xs = t
    if op == "possible":
        return expression(xs[0])
    if op == ">=":
        xs.reverse()
        op = "<="
    name = {"-": "Nat.sub", "+": "Nat.add", "<=": "Nat.leb", "==": "Nat.eqb",
            "<": "Nat.ltb", "count": "nodes", "||": "orb", "&&": "andb", "!": "negb"}[op]
    return "(" + name + " " + " ".join(map(expression, xs)) + ")"


def rank_methods():
    node = json.loads(subprocess.check_output([
        *CLANG, "-x", "c++", "-fsyntax-only", "-Wno-pragma-once-outside-header",
        "-I", str(ROOT/"src"), "-Xclang", "-ast-dump=json", "-Xclang", "-ast-dump-filter=Logical::RankTree",
        str(ROOT/"src/editor/ranktree.h")]))
    record, = (f for f in node["inner"] if f.get("completeDefinition"))
    def method(name):
        f, = (m for m in record["inner"] if m.get("name") == name)
        if f["kind"] == "FunctionTemplateDecl":
            f, = (m for m in f["inner"] if m["kind"] == "CXXMethodDecl")
        if name == "pull":
            _, flag = (p for p in f["inner"] if p["kind"] == "ParmVarDecl")
            checked(flag["name"] == "refresh" and list(map(form, flag["inner"])) == ["True"],
                    "a changed tree shape must rebuild derived summaries")
        code, = (n for n in f["inner"] if n["kind"] == "CompoundStmt")
        return code["inner"]
    return method


def extract_rank(weighted=False):
    method = rank_methods()
    def body(name):
        return list(map(form, method(name)))

    h, size, total, refresh = body("pull")
    checked(h == ("=", "n.height", ("+", 1, ("max", ("height", "n.left"), ("height", "n.right"))))
            and size == ("=", "n.size", ("+", ("+", ("count", "n.left"), 1), ("count", "n.right")))
            and total == ("=", "n.total", ("+", ("+", ("sum", "n.left"), "n.value"), ("sum", "n.right")))
            and refresh == ("IfStmt", "refresh", ("n.memo.rebuild", "n")),
            "AVL aggregate or invalidation")
    bad, change, ok = body("modify")
    flag, mid, chooses, pull, propagate = body("replaceAt")
    checked(bad[0] == "IfStmt" and bad[1][:2] == ("||", ("||", ("!", "t"), ("<", "index", 0)))
            and bad[2] == ("ReturnStmt", "False") and pull == ("pull", ("*", "t"), "changed")
            and change == ("replaceAt", "t", "index", "value", "previous")
            and flag == ("DeclStmt", ("let", "changed")) and propagate == ("ReturnStmt", "changed")
            and ok == ("ReturnStmt", "True"), "point update")
    checked(mid[0] == "DeclStmt" and mid[1][:2] == ("let", "middle"), "middle rank")
    checked(chooses[0] == "IfStmt" and chooses[2] == ("CompoundStmt",
            ("=", "changed", ("!", ("t.memo.equivalent", "t.value", "value"))),
            ("IfStmt", "previous", ("=", ("*", "previous"), ("move", "t.value"))),
            ("=", "t.value", "value")), "rank replacement")
    branch = chooses[3]
    checked(branch[0] == "IfStmt" and branch[2] ==
            ("=", "changed", ("replaceAt", "t.left", "index", "value", "previous"))
            and branch[3][:2] == ("=", "changed")
            and branch[3][2][:2] == ("replaceAt", "t.right") and branch[3][2][3:] == ("value", "previous"),
            "rank descent")
    stop, rank, left, here, tail = body("firstMatching")
    checked(stop[0] == "IfStmt" and stop[1][0] == "||" and stop[1][1][:2] == ("||", ("!", "t"))
            and stop[2] == ("ReturnStmt", ("-", 1)), "pruning")
    checked(rank[0] == "DeclStmt" and rank[1][:2] == ("let", "n"), "absolute rank")
    checked(left[0] == "IfStmt" and left[2] == ("CompoundStmt",
            ("DeclStmt", ("let", "hit", ("firstMatching", "t.left", "start", "from", "possible"))),
            ("IfStmt", (">=", "hit", 0), ("ReturnStmt", "hit"))), "left search")
    checked(here[0] == "IfStmt" and here[2] == ("ReturnStmt", "n") and tail[0] == "ReturnStmt"
            and tail[1][:2] == ("firstMatching", "t.right") and tail[1][3:] == ("from", "possible"),
            "first match")
    # Two projections of the very same assignment: preserve a rank when
    # observing eligibility alone, or store the full (length, flag) pair.
    def point(name, label, flag):
        return f"""Fixpoint {name} t i value :=
  match t with
  | Leaf => Leaf
  | Node l j b r =>
    if {expression(bad[1][2])} then t else
    let mid:={expression(mid[1][2])} in
    if {expression(chooses[1])} then Node l {label} {flag} r
    else if {expression(branch[1])} then Node ({name} l i value) j b r
         else Node l j b ({name} r {expression(branch[3][2][2])} value)
  end.
"""
    if weighted:
        return "Require Import FenceLookup RankProgram.\n" + point(
            "assignRow", "(fst value)", "(snd value)")
    return f"""Require Import FenceLookup.
Fixpoint nodes t :=
  match t with Leaf => 0 | Node l _ _ r => nodes l + 1 + nodes r end.
{point("nativeModify","j","value")}Fixpoint nativeSearch t base low : option nat :=
  match t with
  | Leaf => None
  | Node l _ b r =>
    if {expression(stop[1][1][2])} then None else
    if {expression(stop[1][2])} then None else
    let mid:={expression(rank[1][2])} in
    match (if {expression(left[1])} then nativeSearch l base low else None) with
    | Some hit => Some hit
    | None => if {expression(here[1])} then Some mid
              else nativeSearch r {expression(tail[1][2])} low
    end
  end.
Fixpoint pulls t i :=
  match t with
  | Leaf => 0
  | Node l _ _ r =>
    if {expression(bad[1][2])} then 0 else
    let mid:={expression(mid[1][2])} in
    if {expression(chooses[1])} then 1
    else if {expression(branch[1])} then S (pulls l i)
         else S (pulls r {expression(branch[3][2][2])})
  end.
Fixpoint visits t base low :=
  match t with
  | Leaf => 1
  | Node l _ b r =>
    if {expression(stop[1][1][2])} then 1 else
    if {expression(stop[1][2])} then 1 else
    let mid:={expression(rank[1][2])} in
    let spent:=if {expression(left[1])} then visits l base low else 0 in
    match (if {expression(left[1])} then nativeSearch l base low else None) with
    | Some _ => S spent
    | None => if {expression(here[1])} then S spent
              else S (spent + visits r {expression(tail[1][2])} low)
    end
  end.
"""
