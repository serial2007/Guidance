"""Import the signed-domain gate and the live Anchor::apply decision tree."""
import json
import subprocess

if __package__:
    from .native import CLANG
    from .viewport import ROOT, expr, unique, checked
else:
    from native import CLANG
    from viewport import ROOT, expr, unique, checked


def extract_anchors():
    raw = subprocess.check_output([
        *CLANG, "-fsyntax-only", "-x", "c++", "-I", str(ROOT/"src"),
        "-Xclang", "-ast-dump=json", "-Xclang", "-ast-dump-filter=Logical", "-"],
        input='#include "document/logicalanchors.h"\n', text=True)
    namespace, _ = json.JSONDecoder().raw_decode(raw)
    definitions = {}
    for record in namespace["inner"]:
        name = record.get("name")
        if name not in ("Anchor", "Replacement", "Span", "BlockSlice"):
            continue
        for method in record.get("inner", []):
            if name == "Span" and method["kind"] == "FieldDecl":
                checked(expr(method["inner"][0]) == "0", "empty intersection")
            if method.get("name") in ("empty", "length", "apply", "valid", "contains", "intersect", "of"):
                compound = unique(s for s in method["inner"] if s["kind"] == "CompoundStmt")
                definitions[name, method["name"]] = compound["inner"]

    def result(owner, name):
        ret, = definitions[owner, name]
        checked(ret["kind"] == "ReturnStmt", (owner, name))
        return expr(ret["inner"][0])

    # Check the meaning of the helpers used in the branch expressions.
    # The signed-domain decoder below rejects all negative arguments.
    checked(result("Span","empty")==(">=","this.first","this.end"), "empty span")
    checked(result("Span","length")==("if", ("this.empty",), "0",
                                      ("-", "this.end", "this.first")), "span width")
    checked(result("Anchor","valid")==("&&", (">=", "this.offset", "0"),
                                       ("<=", "this.offset", "units")), "anchor bound")
    check, move, ok = definitions["Anchor","apply"]
    condition, failure = check["inner"]
    checked(expr(condition)==("||", ("!", ("this.valid", "units")),
                              ("!", ("change.valid", "units"))) and
            failure["kind"]=="ReturnStmt" and expr(failure["inner"][0]) is False and
            ok["kind"]=="ReturnStmt" and expr(ok["inner"][0]) is True, "apply guards")

    def term(t):
        values = {"this.offset":"pos", "change.removed.first":"a", "change.removed.end":"b",
                  "this.removed.first":"a", "this.removed.end":"b", "units":"size",
                  "this.inserted":"k", "change.inserted":"k", "0":"0",
                  ("max",):"limit", ("this.removed.length",):"(b-a)",
                  ("change.removed.length",):"(b-a)", ("==","this.affinity","Right"):"right"}
        if t in values:
            return values[t]
        if t[0]=="if":
            return f"(if {term(t[1])} then {term(t[2])} else {term(t[3])})"
        op, a, b = t
        if op in (">=",">"):
            a, b = b, a
        f = {"&&":"andb","<=":"Nat.leb",">=":"Nat.leb",">":"Nat.ltb",
             "-":"Nat.sub","+":"Nat.add"}[op]
        return f"({f} {term(a)} {term(b)})"

    def action(statement):
        if statement["kind"] == "IfStmt":
            predicate, yes, *no = statement["inner"]
            checked(len(no) <= 1, "anchor branches")
            otherwise = action(no[0]) if no else "pos"
            return f"(if {term(expr(predicate))} then {action(yes)} else {otherwise})"
        assign, lhs, rhs = expr(statement)
        checked((assign,lhs)==("=","this.offset"), "anchor assignment")
        return term(rhs)

    def local(n, field):
        var, = n["inner"]
        checked(n["kind"] == "DeclStmt" and var["name"] == field, field)
        return expr(var["inner"][0])

    def interval(e):
        if isinstance(e, str):
            return {"this.first":"lo", "this.end":"hi", "other.first":"start",
                    "other.end":"stop", "position":"start", "length":"nativeLength",
                    "a":"a", "b":"b", "pos":"stop", "1":"1"}[e]
        if e[0] == "if":
            return f"(if {interval(e[1])} then {interval(e[2])} else {interval(e[3])})"
        op,x,y = e
        if op == ">":
            x,y,op = y,x,"<"
        op = {"&&":"andb", "<=":"Nat.leb", "<":"Nat.ltb", "+":"Nat.add", "-":"Nat.sub"}[op]
        return f"({op} {interval(x)} {interval(y)})"

    a, b, span = definitions["Span", "intersect"]
    test, condition, yes, no = expr(span["inner"][0])
    checked(test == "if" and yes == ("construct", "Span", ("fields", "a", "b")) and
            no == ("construct", "Span", ("fields", "fieldDefault", "fieldDefault")), "intersection")
    stop, block = definitions["BlockSlice", "of"]
    checked(expr(block["inner"][0]) == ("fields", ("selection.intersect", ("fields", "position", "stop")),
                                       ("selection.contains", "stop")), "block and separator")
    return f"""
Definition nativeSlice (lo hi start nativeLength:nat) :=
  let stop:={interval(local(stop,"stop"))} in
  let a:={interval(local(a,"a"))} in
  let b:={interval(local(b,"b"))} in
  (if {interval(condition)} then (a,b) else (0,0), {interval(result("Span","contains"))}).
Definition validReplacement (size limit a b k:nat) :=
  {term(result("Replacement", "valid"))}.
Definition nativeAnchor (limit:nat) (size pos a b k:option nat) (right:bool) :=
  match size,pos,a,b,k with
  | Some size, Some pos, Some a, Some b, Some k =>
      if andb (Nat.leb pos size) (validReplacement size limit a b k)
      then Some {action(move)} else None
  | _,_,_,_,_ => None
  end.
"""
