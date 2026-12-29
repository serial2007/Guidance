"""Extract RangeBuilder::middle, including both paired seam repairs.

The loops use explicit fuel. Middle.v proves there is no enabled step
left at exhaustion, that all reads are in range, and that the returned
change reconstructs the proposed value in either direction.
"""
if __package__:
    from .native import checked, declaration
    from .viewport import expr
else:
    from native import checked, declaration
    from viewport import expr


def test(e, guards=()):
    if isinstance(e, str):
        checked(e in {"a", "b", "z", "old", "value", "1"}, e)
        return e
    op, *xs = e
    if op == "&&":
        # Do not evaluate get on a fictitious out-of-bounds element.
        # In particular, moving equality ahead of the short-circuit
        # guards must not verify even if pure boolean algebra agrees.
        left, right = xs
        facts = left[1:] if left[0] == "&&" else (left,)
        return f"(andb {test(left, guards)} {test(right, guards+facts)})"
    if op == "operator[]":
        source, index = xs
        end = {"old":"b", "value":"z"}[source]
        checked((index == "a" and ("<", "a", end) in guards) or
                (index == ("-", end, "1") and (">", end, "a") in guards),
                "read before boundary check")
    if op == ">":
        op = "<"
        xs.reverse()
    name = {"operator==":"Nat.eqb", "operator[]":"get", "boundary":"seam",
            "&&":"andb", "||":"orb", "!":"negb", "<":"Nat.ltb", "-":"Nat.sub"}[op]
    return "(" + name + " " + " ".join(test(x, guards) for x in xs) + ")"


def loop(n, variables, step):
    cond, body = n["inner"]
    actions = body["inner"] if body["kind"] == "CompoundStmt" else [body]
    checked(n["kind"] == "WhileStmt" and list(map(expr,actions)) == [(step,v) for v in variables],
            "paired cursor motion")
    return test(expr(cond))


def extract_middle():
    method = declaration("SourceEdit::RangeBuilder::middle")
    old, value, block = method["inner"]
    checked([old["name"],value["name"]] == ["old","value"], "middle parameters")
    init, left, border, right, edge, result = block["inner"]
    checked([(n["name"], n["type"]["qualType"], expr(n["inner"][0])) for n in init["inner"]] ==
        [("a","qsizetype","0"), ("b","qsizetype",("old.size",)),
         ("z","qsizetype",("value.size",))], "lossless middle cursors")
    fields = expr(result["inner"][0])
    checked(result["kind"] == "ReturnStmt" and fields == ("fields","a",("-","b","a"),"a",("-","z","a")),
            "old and new ranges")
    return f"""From Corelib Require Import Lists.ListDef.
Require Import EditRender Native.
Definition forward (old value:Text) a :=
  let b:=length old in let z:=length value in {loop(left,"a","++")}.
Definition retreat (old value:Text) a := {loop(border,"a","--")}.
Definition backward (old value:Text) a b z := {loop(right,"bz","--")}.
Definition extend (old value:Text) b z := {loop(edge,"bz","++")}.
Fixpoint scan (test:nat->bool) (step:nat->nat) fuel a :=
  match fuel with 0=>a | S k=>if test a then scan test step k (step a) else a end.
Fixpoint paired (test:nat->nat->bool) (step:nat->nat) fuel b z :=
  match fuel with 0=>(b,z) | S k=>if test b z then paired test step k (step b) (step z)
                                else (b,z) end.
Definition alignedStart old value :=
  let a:=scan (forward old value) S (length old) 0 in
  scan (retreat old value) Nat.pred a a.
Definition alignedEnds old value a :=
  let '(b,z):=paired (backward old value a) Nat.pred (length old) (length old) (length value) in
  paired (extend old value) S (length old-b) b z.
Definition middle old value :=
  let a:=alignedStart old value in
  let '(b,z):=alignedEnds old value a in
  ({test(fields[1])},{test(fields[2])},{test(fields[3])},{test(fields[4])}).
"""
