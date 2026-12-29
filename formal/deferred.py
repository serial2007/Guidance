"""Extract the interval accumulated while a viewport is publishing.

Observe the actual post-change origin/length, the two clipped differences,
the componentwise intersection of unchanged edges and the drained span.
The flow's internal shaping and the semantics of Qt signals are separate.
"""

if __package__:
    from .frames import methods, checked, expr, lower, early, init, returned, expect, arrow
else:
    from frames import methods, checked, expr, lower, early, init, returned, expect, arrow


def decode(n, variables):
    if n in variables:
        return variables[n]
    if n[0] == "construct" and n[1] == "int":
        return decode(n[2], variables)
    op = {"noticeUnits": "noticeUnits", "lowerEdge": "lowerEdge", "-": "Nat.sub"}[n[0]]
    _, l, r = n
    return f"({op} {decode(l,variables)} {decode(r,variables)})"


def extract_deferred():
    m = methods("editor/viewpoint.h", "Rendering::ViewportLayout::Unchanged",
                {"observed": 3, "common": 1, "affected": 1})
    m.update(methods("editor/viewpoint.h", "Rendering::ViewportLayout",
                     {"present": 3, "documentChanged": 3}))
    first, remaining, value = m["observed"]
    p = expr(init(first, "first"))
    left = expr(init(remaining, "remaining"))
    fields, origin, tail = expr(value["inner"][0])
    checked((p, left, fields, origin) == (
        ("construct", "int", ("noticeUnits", "units", "pos")),
        ("-", "units", "first"), "fields", "first"), "notice origin")
    checked(tail == ("-", "remaining", ("construct", "int",
            ("noticeUnits", "remaining", "added"))), "notice suffix")
    observed = {"units":"units", "pos":"position", "added":"added", "first":"p", "remaining":"remaining"}
    join, = m["common"]
    label, front, back = expr(join["inner"][0])
    checked(label == "fields", "unchanged edges")
    edges = {obj+"."+field: f"({field} {var})"
             for obj,var in (("this","a"), ("other","b")) for field in ("front","back")}
    span, = m["affected"]
    count = expr(span["inner"][0])
    checked(count == ("-", ("-", "units", "this.front"), "this.back"), count)

    guard, while_busy = m["documentChanged"][0]["inner"]
    expect(guard, "this.publishing")
    capture, done = while_busy["inner"]
    returned(done, None)
    check, save = capture["inner"]
    pending = ("==", "this.pendingRevision", ((("this.document",), "revision"),))
    real = lower(expr(check), {("this.flow.bound",):"bound", ("this.flow.current",):"same", pending:"known"})
    resolve, clear, clipped, join, invalidate = save["inner"]
    known, narrow = resolve["inner"]
    expect(known, pending)
    checked(list(map(expr, narrow["inner"])) == [
        ("=", "position", "this.pendingPos"), ("=", "added", "this.pendingAdded")], "notification scope")
    expect(clear, ("=", "this.pendingRevision", ("-", "1")))
    units = ("-", ((("this.document",), "characterCount"),), "1")
    expect(init(clipped, "change"), ("observed", units, "position", "added"))
    expect(join, ("operator=", "this.deferred", ("if", ("this.deferred.operator bool",),
           (arrow("this.deferred", "common"), "change"), "change")))
    expect(invalidate, ("=", "this.ready", False))

    _, _, _, loop, final = m["present"]
    checked(loop["kind"] == "WhileStmt", "drain all pending intervals")
    condition, discharge = loop["inner"]
    expect(condition, ("this.deferred.operator bool",))
    take, extent, ready, discard, rebase, release, splice, render = discharge["inner"]
    expect(init(take, "edges"), ("operator*", ("exchange", "this.deferred", "nullopt")))
    expect(init(extent, "added"), ("edges.affected", units))
    expect(ready, ("=", "this.ready", False))
    expect(discard, ("this.discardChangedLines", "edges.front", "added"))
    expect(rebase, ("this.rebaseAnchor", "edges.front", "added"))
    expect(release, ("this.release", "default"))
    checked(early(splice, False) == ("!", ("this.flow.changed", "edges.front", "added")), "reindex")
    lhs, draw = render["inner"]
    expect(lhs, "ok")
    _, size, place, coordinate = draw["inner"]
    expect(size, "size")
    expect(coordinate, "this.offset")
    anchored, seek = place["inner"][-1]["inner"]
    checked(early(anchored, ("this.flow.cover", "this.anchor.offset", "this.anchorY",
            "band", "default", "default")) == ("&&", "this.offset", (">=", "this.anchor.offset", "0")),
            "preserve anchor")
    returned(seek, ("this.flow.seek", ("-", "this.offset", ("this.flow.margin",)), "band"))
    returned(final, "ok")
    return f"""Require Import Kernel.
Record Edges := edges {{ front:nat; back:nat }}.
Definition notice units position added :=
  let p := {decode(p,observed)} in
  let remaining := {decode(left,observed)} in
  edges p {decode(tail,observed)}.
Definition combine a b := edges {decode(front,edges)} {decode(back,edges)}.
Definition affected units a := {decode(count,dict(edges,units="units"))}.
Definition capture (bound same known:bool) := {real}.
"""
