"""Lower the two-version range merge of DraftLines::Range."""
if __package__:
    from .viewport import checked, editor_declaration, expr, unique
else:
    from viewport import checked, editor_declaration, expr, unique


def extract_merge():
    f = editor_declaration("draftlines.h", "Logical::DraftLines::Range", "CXXRecordDecl", "Range")
    def body(word):
        m = unique(m for m in f["inner"] if m.get("name") == word)
        return unique(n for n in m["inner"] if n["kind"] == "CompoundStmt")["inner"]
    def guard(stmt):
        cond, fail = stmt["inner"]
        checked(stmt["kind"] == "IfStmt" and fail["kind"] == "ReturnStmt" and
                expr(fail["inner"][0]) is False, "failed merge has no write")
        return expr(cond)
    def result(name):
        ret, = body(name)
        checked(ret["kind"] == "ReturnStmt", name)
        return expr(ret["inner"][0])
    def initial(stmt, word):
        var, = stmt["inner"]
        checked(var["name"] == word, word)
        return expr(var["inner"][0])
    bound = unique(v for v in f["inner"] if v.get("name") == "limit")
    checked(expr(bound["inner"][0]) == ("max",), "integer limit")
    for name, size in (("end","removed"), ("next","added")):
        checked(result(name) == ("+", ("construct", "std::int64_t", "this.start"), "this."+size),
                "widen before summing endpoints")
    checked(result("valid") == ("&&", ("&&", ("&&", ("&&", (">=", "this.start", "0"),
            (">=", "this.removed", "0")), (">=", "this.added", "0")),
            ("<=", ("this.end",), "limit")), ("<=", ("this.next",), "limit")), "signed range")
    pre, lo, hi, before, after, cap, assign, done = body("extend")
    checked(guard(pre) == ("||", ("||", ("||", ("!", ("this.valid",)), ("!", ("b.valid",))),
            (">", "b.start", ("this.next",))), ("<", ("b.end",), "this.start")), "connected union")
    checked(initial(lo, "left") == ("qMin", "this.start", "b.start") and
            initial(hi, "right") == ("qMax", ("this.next",), ("b.end",)), "intermediate coordinates")
    def number(node):
        if isinstance(node, str):
            return {"this.removed":"old", "this.added":"insert", "b.removed":"take",
                    "b.added":"put", "right":"hi"}[node]
        op, x, y = node
        fn = {"+":"Nat.add", "-":"Nat.sub"}[op]
        return f"({fn} {number(x)} {number(y)})"
    checked(guard(cap) == ("||", (">", "oldEnd", "limit"), (">", "newEnd", "limit")),
            "before narrowing")
    checked(expr(assign) == ("operator=", ("*", "this"), ("fields", "left",
            ("construct", "int", ("-", "oldEnd", "left")), ("construct", "int", ("-", "newEnd", "left"))))
            and done["kind"] == "ReturnStmt" and expr(done["inner"][0]) is True, "atomic interval")
    return f"""Require Import Rendering.
Definition validRange limit i n k := andb (Nat.leb (i+n) limit) (Nat.leb (i+k) limit).
Definition extendRange limit a old insert b take put :=
  if andb (andb (validRange limit a old insert) (validRange limit b take put))
          (andb (Nat.leb b (a+insert)) (Nat.leb a (b+take))) then
    let lo:=lower a b in let hi:=upper (a+insert) (b+take) in
    let oldEnd:={number(initial(before,"oldEnd"))} in
    let newEnd:={number(initial(after,"newEnd"))} in
    if andb (Nat.leb oldEnd limit) (Nat.leb newEnd limit) then
      Some (lo,oldEnd-lo,newEnd-lo)
    else None
  else None.
Definition signedRange limit a n k b m y :=
  match a,n,k,b,m,y with
  | Some i, Some old, Some insert, Some j, Some take, Some put=>
      extendRange limit i old insert j take put
  | _,_,_,_,_,_=>None end.
"""
