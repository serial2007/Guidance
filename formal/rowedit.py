"""Import the edge retention rules for SemanticLines::replace.

Slice coordinates here have passed the string and integer guards. The
left and right unmodified fragments belong to the first and last rows.
"""
if __package__:
    from .viewport import checked, editor_declaration, expr, lower, unique
else:
    from viewport import checked, editor_declaration, expr, lower, unique


def extract_rows():
    fn = editor_declaration("semanticlines.h", "Logical::SemanticLines::replace", "CXXMethodDecl", "replace")
    body = unique(c for c in fn["inner"] if c["kind"] == "CompoundStmt")

    def initial(s):
        return [(d["name"], expr(d["inner"][0])) for d in s["inner"]]

    _, rows, sides, offsets, _, _, _, end, start, bounds, tree, splice, point, warm, ret = body["inner"]
    checked(initial(rows) == [("first", ("this.rowAt", "at")), ("last", ("this.rowAt", ("+", "at", "removed")))]
            and initial(sides) == [("a", ("this.line", "first")), ("b", ("this.line", "last"))]
            and initial(offsets) == [("x", ("-", "at", ("this.position", "first"))),
                                     ("y", ("-", ("+", "at", "removed"), ("this.position", "last")))],
            "endpoint projection")
    (z, last), = initial(end)
    (a, first), = initial(start)
    checked((z,a) == ("keepLast","keepFirst") and initial(bounds) == [
            ("start", ("+", "first", "keepFirst")), ("stop", ("-", ("+", "last", "1"), "keepLast"))],
            "retained ranks")
    variables = {
        "x": "hasLeft", "y": "hasBeforeEnd", "keepLast": "stayRight",
        ("inserted.endsWith", "10", "default"): "endsLF",
        ("inserted.startsWith", "10", "default"): "startsLF",
        ("inserted.isEmpty",): "empty",
        ("==", "x", ("a.size",)): "atEnd",
        ("==", "y", ("b.size",)): "noRight",
        ("!=", "first", "last"): "multiline"
    }
    pred, assemble = splice["inner"]
    checked(initial(tree) == [("replacement", ("defaultValue", "Tree"))] and expr(pred) ==
            (">=", ("inserted.size",), ("+", ("construct", "int", "keepFirst"),
                                           ("construct", "int", "keepLast"))), "empty row range")
    part, prefix, middle, suffix, build = assemble["inner"]
    checked(initial(part) == [("part", ("defaultValue", "QString"))] and
            tuple(map(expr, prefix["inner"])) == (("!", "keepFirst"), ("operator+=", "part", ("a.left", "x"))) and
            expr(middle) == ("operator+=", "part", ((("construct", "QStringView", "inserted"), "sliced"),
                "keepFirst", ("-", ("-", ("inserted.size",), "keepFirst"), "keepLast"))) and
            tuple(map(expr, suffix["inner"])) == (("!", "keepLast"),
                ("operator+=", "part", ("b.mid", "y", "default"))) and
            expr(build) == ("operator=", "replacement", ("this.build", "part")), "retained edge spelling")
    one, modify = point["inner"]
    checked(expr(one) == ("&&", ("==", ("-", "stop", "start"), "1"), ("==", ("count", "replacement"), "1"))
            and expr(modify["inner"][0]) == ("modify", "this.tree", "start",
                (("operator->", "replacement"), "value"), "default") and
            expr(warm) == ("prepare", "replacement") and expr(ret["inner"][0]) ==
                ("this.spliceRanks", "start", ("-", "stop", "start"), ("move", "replacement"),
                 "default", "default"), "point / interval dispatch")
    return f"""From Corelib Require Import Lists.ListDef.
Require Import EditRender.
Definition retainedEdges (hasLeft hasBeforeEnd atEnd noRight multiline empty startsLF endsLF:bool) :=
  let stayRight:={lower(last,variables)} in
  ({lower(first,variables)},stayRight).
Definition asCount (b:bool) := if b then 1 else 0.
Definition assembledRows left v right a z :=
  if Nat.leb (asCount a+asCount z) (length v) then
    physical ((if a then nil else left) ++
      firstn (length v-asCount a-asCount z) (skipn (asCount a) v) ++
      (if z then nil else right))
  else nil.
"""
