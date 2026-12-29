"""Translate the selection restriction and receipt in InputRange::restrictChange.

A missing coordinate represents a negative signed argument. The model uses
mathematical addition for the test n > limit - p, including p > limit. It
never truncates that signed difference to a natural number.
"""
if __package__:
    from .native import branch, call, checked, declaration, name, returned, strip, term
else:
    from native import branch, call, checked, declaration, name, returned, strip, term


def field(node):
    node = strip(node)
    if node["kind"] == "MemberExpr":
        checked(name(node["inner"][0]) == "range", "active grant")
        return {"first": "lo", "last": "hi"}[node["name"]]
    word = name(node)
    return "at_" if word == "at" else word


def expr(node):
    n = strip(node)
    if n["kind"] in ("MemberExpr", "DeclRefExpr"):
        return field(n)
    if n["kind"] == "IntegerLiteral":
        return term(n)
    if n["kind"] == "CXXFunctionalCastExpr":
        checked(n["type"]["qualType"] in ("int", "qsizetype"), "offset cast")
        return expr(n["inner"][0])
    if n["kind"] == "BinaryOperator":
        a, b = map(expr, n["inner"])
        if n["opcode"] == ">":
            return f"(Nat.ltb {b} {a})"
        op = {"-": "Nat.sub", "+": "Nat.add", "<": "Nat.ltb"}[n["opcode"]]
        return f"({op} {a} {b})"
    if n["kind"] == "UnaryOperator":
        checked(n["opcode"] == "!", "negation")
        return f'(negb {expr(n["inner"][0])})'
    if n["kind"] == "ConditionalOperator":
        test, yes, no = map(expr, n["inner"])
        return f"(if Nat.eqb {test} 0 then {no} else {yes})"
    fn, args = call(n)
    if fn == "permits":
        checked(name(args[0]) == "range", "bound selection")
        return "(permits lo hi " + " ".join(map(expr, args[1:])) + ")"
    checked(fn == "spliceable", fn)
    return "(spliceable " + " ".join(map(expr, args)) + ")"


def fail_if(stmt):
    guards, fail = branch(stmt)
    returned(fail, False)
    return [expr(g) for g in guards]


def store(stmt, var, op="="):
    lhs, rhs = stmt["inner"]
    checked(stmt["opcode"] == op and field(lhs) == var, var)
    return expr(rhs)


def local(stmt, word):
    decl, = stmt["inner"]
    checked(decl["name"] == word, word)
    return decl["inner"][0]


def extract_restriction():
    # On this path all four inputs are nonnegative. Check that Grant's
    # overload only tests their signs and delegates in the original order.
    grant = declaration("SourceEdit::Grant::permits")
    result, = grant["inner"][-1]["inner"]
    checked(result["kind"] == "ReturnStmt", "grant result")
    guards, target = result["inner"][0]["inner"]
    checked(result["inner"][0]["opcode"] == "&&", "grant conjunction")
    fn, operands = call(target)
    checked(fn == "permits" and [name(x) for x in operands] == ["first", "last", "pos", "count"],
            "grant delegation")
    for word in ("count", "pos", "last", "first"):
        if word != "first":
            checked(guards["opcode"] == "&&", "grant sign guards")
            guards, sign = guards["inner"]
        else:
            sign = guards
        x, y = sign["inner"]
        checked(sign["opcode"] == ">=" and name(x) == word and term(y) == "0", "grant sign")
    f = declaration("SourceEdit::InputRange::restrictChange")
    *args, body = f["inner"]
    checked([p["name"] for p in args] == ["range", "pos", "removed", "added"], "receipt arguments")
    lim, pre, initial, wide, origin, post, p, n, k, z, ok = body["inner"]
    base = local(lim, "limit")
    checked(base["opcode"] == "-" and call(base["inner"][0]) == ("max", [])
            and expr(base["inner"][1]) == "1", "editable length limit")
    tests = fail_if(pre)
    checked(tests[:4] == [f"(Nat.ltb {x} 0)" for x in ("pos", "removed", "added", "lo")],
            "all negative coordinates")
    checked(tests[4:] == ["(Nat.ltb hi lo)", "(Nat.ltb limit hi)",
                          "(Nat.ltb (Nat.sub limit pos) removed)"], "signed bounds")
    tests = tests[4:6] + ["(Nat.ltb limit (pos + removed))"]
    zero = expr(local(initial, "outside"))
    (condition,), outside = branch(wide)
    edges, delta, fit = outside["inner"]
    l, r = fail_if(edges)
    count = store(delta, "outside")
    fits, = fail_if(fit)
    at = expr(local(origin, "at"))
    cannot, = fail_if(post)
    put = store(p, "pos")
    take = store(n, "removed", "-=")
    give = store(k, "added", "-=")
    end = store(z, "hi")
    returned(ok, True)
    guards = "\n    ".join(f"if {g} then None else" for g in tests)
    return f"""Require Import Kernel.
Definition nativeOutside (lo hi pos removed added:nat) :=
  if {expr(condition)} then
    if {l} then None else if {r} then None else
    let outside := {count} in
    if {fits} then None else Some outside
  else Some {zero}.
Definition nativeReceipt (limit lo hi pos removed added outside:nat) :=
  let at_ := {at} in
  if {cannot} then None else
  let pos := {put} in
  let removed := removed - {take} in
  let added := added - {give} in
  Some (pos,removed,added,{end}).
Definition nativeRestrict limit (first last start old fresh:option nat) :=
  match first,last,start,old,fresh with
  | Some lo,Some hi,Some pos,Some removed,Some added =>
    {guards}
    match nativeOutside lo hi pos removed added with
    | Some outside => nativeReceipt limit lo hi pos removed added outside
    | None => None
    end
  | _,_,_,_,_ => None
  end.
"""
