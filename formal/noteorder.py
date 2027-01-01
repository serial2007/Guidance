"""Extract the raw-order summaries of the persistent annotation tree.

The aggregate uses raw coordinates. Lazy displacement affects only the
visible position used to cut the page. It does not move the raw grant.
"""
if __package__:
    from .frames import methods, init, expect, checked, early, returned, expr, strip, arrow
else:
    from frames import methods, init, expect, checked, early, returned, expr, strip, arrow


def extract_notes():
    src = "document/sourceformat.cpp"
    ns = "SourceFormat::OriginRuns"
    m = methods(src, ns+"::Page", dict(includeNotes=2, firstNote=None, pastNote=None))
    for field in ("firstNote", "pastNote"):
        expect(m[field], ("-", "1"))
    m.update(methods(src, ns, dict(annotate=4, leaf=1, branch=1)))
    m.update(methods("editor/editor.h", "Editor", dict(describeGrid=3, describeMarkers=3)))
    return lower(m)


def lower(m):
    empty, first, last = m["includeNotes"]
    checked(early(empty, None) == ("<", "begin", "0"), "no summary in an empty subtree")
    checked(tuple(map(expr, first["inner"])) == (("<", "this.firstNote", "0"),
            ("=", "this.firstNote", "begin")), "keep first raw edge")
    expect(last, ("=", "this.pastNote", "stop"))
    note = arrow("page", "includeNotes")
    branch = m["branch"][-3]["inner"][-1]["inner"][-4]
    expect(branch, (note, arrow("child.node", "firstNote"), arrow("child.node", "pastNote")))
    guard, leaf = m["leaf"][-3]["inner"][-1]["inner"][-4]["inner"]
    expect(guard, ("&&", ("&&", ("item.retained",), ("item.writing.operator bool",)),
                   ("!", arrow("item.writing", "consumed"))))
    expect(leaf, (note, arrow("item.writing", "first"), arrow("item.writing", "last")))
    lookup, valid, prior, next_, ordered, unit, cut, copy, record, assign, done = m["annotate"]
    expect(init(lookup, "owner"), ("lookup", "this.root", "position"))
    reject = ("!", ("owner.operator bool",))
    for term in [("!", (arrow("owner", "retained"),)),
                 ("!=", ("+", arrow("owner", "original"), ("-", "position", arrow("owner", "start"))), "original"),
                 "writing.units", "writing.consumed", ("!=", "writing.body", "original"),
                 ("<", "writing.first", "0"), ("<", "writing.last", "writing.first"),
                 ("!", ("writing.source.isValidUtf16",)),
                 ("!", ("boundary", "source", "writing.first")),
                 ("!", ("boundary", "source", "writing.last"))]:
        reject = ("||", reject, term)
    checked(early(valid, False) == reject, "annotation anchor, extent, UTF-16 and both seams")
    expect(init(prior, "prior"), ("clip", "this.root", "position", True))
    expect(init(next_, "next"), ("clip", "this.root", ("+", "position", "1"), False))
    right = arrow("next.node", "firstNote")
    checked(early(ordered, False) == ("||", ("&&", ("prior.node.operator bool",),
            (">", arrow("prior.node", "pastNote"), "writing.first")),
            ("&&", ("&&", ("next.node.operator bool",), (">=", right, "0")),
            (">", "writing.last", right))), "both immediate immutable neighbours")
    expect(init(unit, "unit"), ("operator*", "owner"))
    expect(cut, ("unit.slice", ("-", "position", "unit.start"), "1"))
    expect(copy, ("operator=", "writing.source", ("ownedText", ("move", "writing.source"))))
    expect(record, ("operator=", "unit.writing", ("make_shared", ("move", "writing"))))
    op, root, joined = strip(assign)["inner"]
    join, pair, suffix = strip(joined)["inner"]
    merge, prefix, item = strip(pair)["inner"]
    build, items = strip(item)["inner"]
    checked(list(map(expr, (op,root,join,merge,prefix,build,suffix))) ==
            ["operator=", "this.root", "join", "join", "prior", "leaf", "next"], "replace one leaf")
    expect(strip(items)["inner"][0]["inner"][0], ("fields","unit"))
    returned(done, True)
    for stmt, a, z, wire in [
        (m["describeGrid"][-3], "first", arrow("grid", "start"), ("move", "next")),
        (m["describeMarkers"][-3]["inner"][-1]["inner"][-1], "at", ("+", "at", "1"),
         ("construct", "QString", "mark"))]:
        note_args = ("fields", "original", "0", "0", a, z, wire, *(["fieldDefault"]*4),
                     ("defaultValue", "std::shared_ptr<const Boundary>"))
        checked(early(stmt, False) == ("!", ("runs.annotate", "this.markdown", "anchor", "original",
                ("construct", "Written", note_args))), "same source as the command")
    return PROGRAM


PROGRAM = """From Corelib Require Import Lists.ListDef.
Require Import EditRender Native.
Record Note:=note { first:nat; past:nat; payload:Text }.
Definition Summary:=(option (nat*nat))%type.
Definition includeNotes (previous incoming:Summary):Summary:=
 match incoming with
 | None=>previous
 | Some (a,z)=>match previous with None=>Some (a,z) | Some (b,_)=>Some (b,z) end
 end.
Fixpoint collect previous (pages:list Summary):=
 match pages with []=>previous | h::t=>collect (includeNotes previous h) t end.
Definition single x:Summary:=Some (first x,past x).
Definition leaf xs:=collect None (map single xs).
Definition branch xss:=collect None (map leaf xss).
Definition before (prior:Summary) x:=
 match prior with None=>true|Some (_,z)=>Nat.leb z (first x) end.
Definition after x (next:Summary):=
 match next with None=>true|Some (a,_)=>Nat.leb (past x) a end.
Definition admit source x prior next :=
 andb (andb (Nat.leb (first x) (past x))
      (andb (seam source (first x)) (seam source (past x))))
      (andb (before prior x) (after x next)).
Definition insert source x prior next :=
 if admit source x (leaf prior) (leaf next) then Some (prior++x::next) else None.
"""
