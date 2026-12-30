"""Translate the actual staged decision tree, including branch order."""
import json
import subprocess

if __package__:
    from .native import CLANG, checked
    from .viewport import ROOT, expr, unique
else:
    from native import CLANG, checked
    from viewport import ROOT, expr, unique


def extract_delimiter():
    source = ROOT / "src/document/delimiterkernel.h"
    ast = json.loads(subprocess.check_output([
        *CLANG, "-x", "c++", "-Wno-pragma-once-outside-header",
        "-fsyntax-only", "-Xclang", "-ast-dump=json", str(source)]))
    ns = unique(n for n in ast["inner"] if n.get("name") == "DelimiterKernel")
    out = []
    tags = {}
    for decl in ns["inner"]:
        if decl["kind"] != "EnumDecl":
            continue
        fields = decl["inner"]
        checked(all(f["kind"] == "EnumConstantDecl" and not f.get("inner") for f in fields),
                "states must have distinct representations")
        tags[decl["name"]] = [f["name"] for f in fields]
        out.append("Inductive " + decl["name"] + " := " + " | ".join(tags[decl["name"]]) + ".")
    def lower(x):
        if isinstance(x, str):
            checked(x in args or x in tags["Action"], x)
            return x
        op, *xs = x
        if op in ("==", "!="):
            name, tag = xs
            checked(tag in tags[args[name]], tag)
            a, b = ("true", "false") if op == "==" else ("false", "true")
            return f"(match {name} with {tag}=>{a} | _=>{b} end)"
        if op == "if":
            c, yes, no = map(lower, xs)
            return f"(if {c} then {yes} else {no})"
        symbol = {"!":"negb", "&&":"andb", "||":"orb"}[op]
        return f"({symbol} {' '.join(map(lower, xs))})"

    def result(exit_):
        checked(exit_["kind"] == "ReturnStmt", "action must terminate")
        value, = exit_["inner"]
        return lower(expr(value))

    for name in ("decide", "authorize"):
        fn = unique(n for n in ns["inner"] if n.get("name") == name)
        *params, body = fn["inner"]
        checked(fn["constexpr"] and body["kind"] == "CompoundStmt", "pure decision")
        args = {p["name"]:p["type"]["qualType"] for p in params}
        sig = " ".join(f"({k}:{v})" for k,v in args.items())
        out.append(f"Definition {name} {sig} : Action :=")
        *steps, final = body["inner"]
        for step in steps:
            checked(step["kind"] == "IfStmt", "unrecognized side effect in decision")
            test, done = step["inner"]
            out.append(f"  if {lower(expr(test))} then {result(done)} else")
        out.append("  " + result(final) + ".")
    return "\n".join(out) + "\n"
