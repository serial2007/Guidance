"""Extract the row damage reduction from ViewportLayout::install.

Treat the geometry measurements as inputs, not as proof of glyph bounds.
This projection covers the local paint decision, both rectangles passed
to the union and the final update request. Other statements in install()
are not interpreted. Stop on an unfamiliar branch or geometry expression.
"""
import json
from pathlib import Path
import shlex
import subprocess

if __package__:
    from . import provenance
    from .native import CLANG, checked
else:
    import provenance
    from native import CLANG, checked

ROOT = Path(__file__).resolve().parents[1]


def editor_declaration(header, qualified, kind, name, *, definition=False, arity=None):
    flags = shlex.split(subprocess.check_output([
        "pkg-config", "--cflags", "Qt6Widgets", "Qt6Svg", "Qt6PrintSupport",
        "Qt6Network", "Qt6Concurrent"], text=True))
    stream = subprocess.check_output([
        *CLANG, "-fsyntax-only", "-x", "c++",
        "-I", str(ROOT / "src"), "-I", str(ROOT / "third_party/qmarkdowntextedit"),
        *flags, "-Xclang", "-ast-dump=json", "-Xclang",
        "-ast-dump-filter=" + qualified, "-"],
        input=f'#include "editor/{header}"\n', text=True)
    parser = json.JSONDecoder()
    while stream.strip():
        stream = stream.lstrip()
        node, stop = parser.raw_decode(stream)
        if node["kind"] == kind and node["name"] == name and (
                arity is None or sum(child["kind"]=="ParmVarDecl" for child in node["inner"])==arity) and (
                not definition or any(child.get("kind")=="CompoundStmt" for child in node.get("inner",()))):
            provenance.observe(ROOT/"src/editor"/header, node, qualified)
            return node
        stream = stream[stop:]
    raise ValueError("No definition of " + qualified)


def installation():
    return editor_declaration("viewpoint.h", "Rendering::ViewportLayout::install", "CXXMethodDecl", "install")


def strip(n):
    while n.get("kind") in {"ImplicitCastExpr", "MaterializeTemporaryExpr",
                           "ExprWithCleanups", "ParenExpr", "CXXBindTemporaryExpr"}:
        n, = n["inner"]
    return n


def walk(n):
    yield n
    for c in n.get("inner", ()):
        yield from walk(c)


def expr(n):
    n = strip(n)
    k = n["kind"]
    xs = n.get("inner", [])
    if k == "UnresolvedLookupExpr":
        return n["name"]
    if k == "DeclRefExpr":
        return n["referencedDecl"]["name"]
    if k in ("IntegerLiteral", "CharacterLiteral"):
        return str(n["value"])
    if k == "CXXThisExpr":
        return "this"
    if k == "CXXNullPtrLiteralExpr":
        return "nullptr"
    if k in ("MemberExpr", "CXXDependentScopeMemberExpr"):
        base = expr(xs[0])
        name = n["name"] if k == "MemberExpr" else n["member"]
        return base + "." + name if isinstance(base, str) else (base, name)
    if k == "ArraySubscriptExpr":
        return ("subscript", *map(expr, xs))
    if k == "UnaryOperator":
        return (n["opcode"], expr(xs[0]))
    if k in ("BinaryOperator", "CompoundAssignOperator"):
        return (n["opcode"], expr(xs[0]), expr(xs[1]))
    if k == "ConditionalOperator":
        return ("if", *map(expr, xs))
    if k == "CXXBoolLiteralExpr":
        return n["value"]
    if k in ("CallExpr", "CXXMemberCallExpr", "CXXOperatorCallExpr"):
        return tuple(map(expr, xs))
    if k == "CXXConstructExpr" and len(xs) == 1:
        return expr(xs[0])
    if k == "CXXConstructExpr" and not xs:
        return ("defaultValue", n["type"]["qualType"])
    if k == "InitListExpr":
        return ("fields", *map(expr, xs))
    if k == "CXXFunctionalCastExpr" and len(xs) == 1:
        return ("construct", n["type"]["qualType"], expr(xs[0]))
    if k == "CXXTemporaryObjectExpr":
        return ("rect", *map(expr, xs))
    if k == "CXXDefaultInitExpr":
        return "fieldDefault"
    if k == "CXXDefaultArgExpr":
        return "default"
    raise ValueError(k)


def lower(value, leaves):
    if value in leaves:
        return leaves[value]
    if isinstance(value, tuple) and value[0] in ("&&", "||", "!"):
        name = {"&&": "andb", "||": "orb", "!": "negb"}[value[0]]
        return "(" + name + " " + " ".join(lower(v, leaves) for v in value[1:]) + ")"
    raise ValueError(value)


def unique(seq):
    item, = seq
    return item


def extract_install(method=None):
    if method is None:
        method = installation()
    body = unique(n for n in method["inner"] if n["kind"] == "CompoundStmt")

    def init(var):
        decl = unique(n for n in walk(body) if n.get("kind") == "VarDecl" and n["name"] == var)
        return decl["inner"][-1]

    partial = expr(init("partial"))
    checked(partial[0] == "comparable", partial)
    flags = {"this.localEdit": "localEdit",
             ("==", "old.first", "next.first"): "firstRow",
             ("==", "old.end", "next.end"): "endRow",
             ("==", "this.offset", "scroll"): "track",
             ("==", "this.installedCount", ((("this.document",),"blockCount"),)): "countOK",
             ("==", ("oldRows.size",), ("-", "next.end", "next.first")): "shape"}
    begin = "(comparable " + " ".join(lower(v, flags) for v in partial[1:]) + ")"

    # The lambda must union an outward expansion; both halves matter.
    lam = init("include")
    form = unique(n for n in walk(lam) if n.get("kind")=="LambdaExpr")
    draw, = form["inner"][-1]["inner"]
    expand = expr(draw)
    checked(expand == ("operator|=", "damage",
            ("box.adjusted", "0", ("/", ("-", ("box.height",)), "2"),
             "0", ("/", ("box.height",), "2"))), expand)

    branch = unique(n for n in walk(body)
                    if n.get("kind") == "IfStmt" and n["inner"][-1].get("kind") == "CompoundStmt"
                    and any(v.get("name")=="sameBox" for v in walk(n)))
    test, cond = branch["inner"]
    checked(expr(test) == "partial", "partial damage guard")
    box, change = cond["inner"]
    equalities = {("==", ("previous.box."+method,), ("row.box."+method,)): key
                  for method, key in (("x", "sx"), ("y", "sy"), ("width", "sw"), ("height", "sh"))}
    geometry = lower(expr(init("sameBox")), equalities)
    comparison, contents = change["inner"]
    same = expr(comparison)
    checked(same == ("!", ("samePaint", ("==", "previous.id", "id"), "sameBox")), same)
    update, sub = contents["inner"]
    assign = expr(update)
    checked(assign[:2] == ("=", "partial") and assign[2][0] == "boundedChange", assign)
    props = {"previous.prose":"oldProse", "row.prose":"nextProse",
             ("previous.box.isValid",):"oldValid", ("row.box.isValid",):"nextValid"}
    bounds = "(boundedChange " + " ".join(lower(v, props) for v in assign[2][1:]) + ")"
    inner, output = sub["inner"]
    checked(expr(inner) == "partial", "row damage guard")
    ops = []
    for op in output["inner"]:
        call, fn, rect = expr(op)
        checked((call, fn) == ("operator()", "include"), (call,fn))
        ops.append({"previous.box":"true", "row.box":"false"}[rect])
    union = " :: ".join(ops + ["nil"])
    check, yes, no = body["inner"][-2]["inner"]
    checked(expr(check) == ("localDamage", "partial", ("damage.isValid",),
                            ("==", ("previous.width",), "this.width")), expr(check))
    checked(expr(no) == ("this.update", "default"), expr(no))
    expression = expr(yes)
    checked(expression == ("this.update",
            ((("rect","0",("-",("+","this.offset",("damage.top",)),"4"),
              "this.width",("+",("damage.height",),"8")), "toAlignedRect"),)), expression)
    return f"""
Definition beginRows (localEdit firstRow endRow track countOK shape:bool) := {begin}.
Definition retained (sameId sx sy sw sh:bool) := samePaint sameId {geometry}.
Definition canBound (oldProse oldValid nextProse nextValid:bool) := {bounds}.
Definition includePrevious : list bool := {union}.
"""
