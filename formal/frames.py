"""Read publication guards from the production viewport and image cache.

Qt queries may run client code. Keep the before and after observations
distinct. Shared owners, file stamps and geometry are opaque values here.
Check effect order around each observation, including the key passed to the
cache. Decoding, allocation and determination of visibility are external.
"""
import json
import shlex
import subprocess

if __package__:
    from . import provenance
    from .native import CLANG, checked
    from .viewport import ROOT, expr, strip, unique, lower
else:
    import provenance
    from native import CLANG, checked
    from viewport import ROOT, expr, strip, unique, lower


def methods(source, namespace, wanted):
    flags = shlex.split(subprocess.check_output([
        "pkg-config", "--cflags", "Qt6Widgets", "Qt6Network", "Qt6PrintSupport",
        "Qt6Svg", "Qt6Concurrent", "Qt6DBus"], text=True))
    stream = subprocess.check_output([
        *CLANG, "-I", str(ROOT / "src"), "-I", str(ROOT / "third_party/qmarkdowntextedit"),
        "-x", "c++", "-Wno-pragma-once-outside-header", "-fsyntax-only", *flags,
        "-Xclang", "-ast-dump=json", "-Xclang", "-ast-dump-filter=" + namespace + "::",
        str(ROOT / "src" / source)], text=True)
    decoder = json.JSONDecoder()
    pos = 0
    result = {}
    while pos < len(stream):
        if stream[pos].isspace():
            pos += 1
            continue
        node, pos = decoder.raw_decode(stream, pos)
        name = node.get("name")
        if name not in wanted:
            continue
        if node["kind"] == "FieldDecl" and wanted[name] is None:
            checked(name not in result and node.get("hasInClassInitializer"), name)
            result[name] = unique(node["inner"])
            continue
        if node["kind"] == "FunctionTemplateDecl":
            node = unique(n for n in node["inner"] if n["kind"] == "CXXMethodDecl"
                          and not any(c.get("kind") == "TemplateArgument" for c in n.get("inner", ())))
        if node["kind"] not in ("CXXMethodDecl", "CXXConstructorDecl"):
            continue
        args = [x for x in node.get("inner", ()) if x["kind"] == "ParmVarDecl"]
        for part in node.get("inner", ()):
            if part["kind"] == "CompoundStmt" and len(args) == wanted[name]:
                checked(name not in result, name)
                provenance.observe(ROOT / "src" / source, node, namespace+"::"+name)
                result[name] = part["inner"]
    checked(result.keys() == wanted.keys(), wanted.keys() - result.keys())
    return result


def expect(n, value):
    actual = expr(n)
    checked(actual == value, (actual, value))


def init(n, name, kind=None):
    item, = n["inner"]
    checked(n["kind"] == "DeclStmt" and item["name"] == name, name)
    if kind:
        checked(item["type"]["qualType"] == kind, item["type"])
    return strip(item["inner"][-1])


def returned(n, value):
    checked(n["kind"] == "ReturnStmt", "return")
    if value is None:
        checked(not n.get("inner"), "void")
    else:
        expect(unique(n["inner"]), value)


def early(n, value):
    checked(n["kind"] == "IfStmt", "guard")
    test, exit_branch = n["inner"]
    returned(exit_branch, value)
    return expr(test)


def gate(test, leaves):
    checked(test[0] == "deliver" and len(test) == 5, test)
    return "(Kernel.deliver " + " ".join(lower(v, leaves) for v in test[1:]) + ")"


def arrow(var, field):
    return (("operator->", var), field)


def image_program(m):
    old, decision, new, attach, result = m["bind"]
    expect(init(old, "old"), ("this.placements.value", "key"))
    same, keep, replace = decision["inner"]
    identity = lower(expr(same), {("old.operator bool",): "occupied",
        ("operator==", arrow("old", "source"), "source"): "sameSource",
        ("==", arrow("old", "embeddedKey"), "embeddedKey"): "sameEmbedded"})
    checked(early(unique(keep["inner"]), "old") ==
            ("operator==", arrow("old", "target"), "target"), "same target")
    drop, count = replace["inner"]
    expect(drop, ("this.forget", "key"))
    checked(list(map(expr, count["inner"])) == [("source.operator bool",),
            ("++", arrow("source", "references"))], "source attach")
    expect(init(new, "next"), ("make_shared",
        ("construct", "Binding", ("fields", "source", "embeddedKey", "target"))))
    expect(attach, ("this.placements.insert", "key", "next"))
    returned(result, "next")

    take, missing, remove, owner, release = m["forget"]
    expect(init(take, "old"), ("this.placements.take", "key"))
    checked(early(missing, None) == ("!", ("old.operator bool",)), "empty slot")
    expect(remove, ("this.scaled.remove", "key"))
    expect(init(owner, "owner"), arrow("old", "source"))
    terminal, discard = release["inner"]
    path = arrow("owner", "path")
    last = lower(expr(terminal), {("owner.operator bool",): "external",
        ("==", ("--", arrow("owner", "references")), "0"): "lastSlot",
        ("operator==", ("this.sources.value", path), "owner"): "registered"})
    expect(discard, ("this.discard", path))
    store = m["storeDisplay"]
    checked(early(store[0], None) == ("||", ("image.isNull",),
            ("operator!=", ("this.placements.value", "key"), "placement")), "tile guard")
    expect(store[2], ("this.scaled.remove", "key"))
    insert = store[-1]["inner"][1]["inner"]
    checked([expr(v) for v in insert[:2]] == ["this.scaled.insert", "key"], "display key")
    for method, index in (("clear", 0), ("revalidate", 0), ("forDisplay", 1)):
        expect(m[method][index], ("this.inspection.reset",))

    src, _, file, size, busy, inc, reserve, _, _, weak, sent, connect, _, schedule = m["request"]
    expect(init(src, "source"), arrow("placement", "source"))
    expect(init(file, "file"), arrow("source", "path"))
    expect(init(size, "target"), arrow("placement", "target"))
    expect(busy, ("=", arrow("source", "busy"), True))
    expect(inc, ("++", "this.running"))
    expect(init(weak, "ticket", "std::weak_ptr<Source>"), "source")
    expect(init(sent, "issued", "std::weak_ptr<const Binding>"), "placement")
    call, watch, signal, context, callback, mode = strip(connect)["inner"]
    checked(list(map(expr, [call, watch, signal, context, mode])) == [
        "connect", "watch", ("&", "finished"), ("this.receiver.get",), "SingleShotConnection"],
        "one reply with receiver lifetime")
    _, *captured, body = strip(callback)["inner"]
    checked(list(map(expr, captured)) ==
            ["this", "watch", "file", "key", "target", "ticket", "issued", "cost"],
            "reply capture")
    invalidate, dec, refund, release, pin, resource, redraw = body["inner"]
    expect(invalidate, ("this.inspection.reset",))
    expect(dec, ("--", "this.running"))
    for operation, op in ((reserve, "+="), (refund, "-=")):
        checked(operation["opcode"] == op and list(map(expr, operation["inner"])) ==
                ["this.reserved", "cost"], op)
    expect(release, ("watch.deleteLater",))
    expect(init(pin, "owner"), ("ticket.lock",))
    attached, use = resource["inner"]
    live = lower(expr(attached), {("owner.operator bool",): "pinned",
        ("operator==", "owner", ("this.sources.value", "file")): "registered"})
    clear, accept = use["inner"]
    expect(clear, ("=", arrow("owner", "busy"), False))
    stamp, read = accept["inner"]
    expect(stamp, (arrow("owner", "matches"), ("construct", "QFileInfo", "file")))
    value, original, active, apply = read["inner"]
    expect(init(value, "result"), ("watch.result",))
    expect(original, ("this.storeOriginal", "file", "result"))
    expect(init(active, "active"), ("issued.lock",))
    test, install = apply["inner"]
    op, locked, deliver = expr(test)
    checked((op, locked) == ("&&", ("active.operator bool",)), "weak placement")
    reply = gate(deliver, {
        ("operator==", arrow("active", "source"), "owner"): "sameSource",
        ("operator==", "active", ("this.placements.value", "key")): "sameBindingAtKey",
        ("operator==", "owner", ("this.sources.value", "file")): "sameFile",
        ("operator==", arrow("active", "target"), "target"): "sameSize"})
    tile, failed = install["inner"]
    expect(tile, ("this.storeDisplay", "key", "active", "result.display"))
    expect(failed, ("=", arrow("owner", "failed"), ("||", ("result.display.isNull",),
           ("!", ("this.scaled.contains", "key")))))
    checked(list(map(expr, redraw["inner"])) == [("this.repaint.operator bool",),
            ("operator()", "this.repaint", ("exchange", "this.damage", ("rect",)))], "repaint")
    future, worker = strip(schedule)["inner"]
    expect(future, "watch.setFuture")
    run, _, decode = strip(worker)["inner"]
    expect(run, "run")
    _, done = strip(decode)["inner"][-1]["inner"]
    returned(done, ("render", "file", "target", "original", "bytes"))
    return f"""Definition preserve (occupied sameSource sameEmbedded:bool) := {identity}.
Definition releaseOriginal (external lastSlot registered:bool) := {last}.
Definition acceptFile (pinned registered unchanged:bool) := andb {live} unchanged.
Definition acceptTile (sameSource sameBindingAtKey sameFile sameSize:bool) := {reply}."""

def retain_program(b):
    empty, fresh, pin, hidden, inspect, stop, reset, budget, remove, done = b
    checked(early(empty, ("current",)) == ("this.placements.isEmpty",), "empty cache")
    expect(fresh, ("operator=", "this.inspection", ("make_shared",)))
    expect(init(pin, "ticket", "const std::weak_ptr<Inspection>"), "this.inspection")
    expect(init(hidden, "hidden"), ("defaultValue", "QList<Slot>"))
    for loop, seq in ((inspect, ("this.placements.keys",)), (remove, ("as_const", "hidden"))):
        checked(loop["kind"] == "CXXForRangeStmt", "key traversal")
        expect(unique(loop["inner"][1]["inner"])["inner"][-1], seq)
    mark, cancelled = inspect["inner"][-1]["inner"]
    checked(list(map(expr, mark["inner"])) == [
        ("!", ("visible", "key.first", "key.second")), ("hidden.append", "key")], "hidden set")
    checked(early(cancelled, False) == ("ticket.expired",), "per-key cancellation")
    veto = lower(early(stop, False), {("current",): "fresh", ("ticket.expired",): "(negb ticket)"})
    expect(reset, ("this.inspection.reset",))
    expect(budget, ("=", "this.remaining", "frameBudget"))
    expect(remove["inner"][-1], ("this.forget", "key"))
    returned(done, True)
    return f"Definition canPrune (fresh ticket:bool) := negb {veto}."


def publication_program(m):
    checked(list(map(expr, m["revoke"])) == [("this.preparing.reset",), ("this.resident.reset",)],
            "revoke")
    begin, create, put, sync, *measure, frame, ready, finish, done = m["prepare"]
    expect(begin, ("this.revoke",))
    expect(init(create, "snapshot"), ("make_shared",))
    expect(put, ("operator=", "this.preparing", "snapshot"))
    expect(sync, ("this.synchronize",))
    expect(init(measure[0], "next"), ("operator*", "snapshot"))
    expect(init(frame, "frame", "const Frame"), ("move", "snapshot"))
    abort, refresh, valid = init(ready, "ready")["inner"][-1]["inner"]
    checked(early(abort, False) == ("operator!=", ("this.preparing.lock",), "frame.data"),
            "identity before geometry")
    expect(init(refresh, "unchanged"), ("this.matches", "frame"))
    host = ("||", ("this.body.operator bool",), ("this.source.operator bool",))
    ok = gate(expr(unique(valid["inner"])), {host: "alive",
        ("operator==", "this.bound", ("this.document",)): "attached",
        ("operator==", ("this.preparing.lock",), "frame.data"): "stillPreparing",
        ("this.resident.has_value",): "installed", "unchanged": "measured"})
    outer, commit = finish["inner"]
    expect(outer, ("operator()", "ready"))
    prune, publish = commit["inner"]
    call, inspect, verify = init(prune, "retained")["inner"]
    expect(call, "this.pixels.retain")
    checked(inspect["kind"] == "LambdaExpr", "visibility callback")
    expect(verify, "ready")
    test, accept = publish["inner"]
    expect(test, "retained")
    checked(list(map(expr, accept["inner"])) == [
        ("this.preparing.reset",), ("this.resident.emplace", "frame")], "publish frame")
    returned(done, "frame")

    first, copy, result = m["current"]
    resident = arrow("this.resident", "data")
    initial = lower(early(first, False), {("this.resident.operator bool",): "hadFrame",
        ("operator!=", "frame.data", resident): "(negb sameBefore)"})
    expect(init(copy, "pinned", "const Frame"), "frame")
    final = lower(expr(unique(result["inner"])), {("this.matches", "pinned"): "measured",
        ("this.resident.operator bool",): "hasFrame",
        ("operator==", "pinned.data", resident): "sameAfter"})
    return f"""Definition ready (started alive attached stillPreparing installed measured:bool) :=
  if started then {ok} else false.
Definition currentFrame (hadFrame sameBefore measured hasFrame sameAfter:bool) :=
  if {initial} then false else {final}."""


def paint_program(b):
    phases, retry = b
    test, first = phases["inner"]
    expect(test, ("this.current", "frame"))
    dispatch, next_phase = first["inner"]
    lookup, layout, projected, native = dispatch["inner"]
    expect(init(lookup, "layout"), ("this.readLayout",))
    expect(layout, "layout")
    apply, pixels, body = projected["inner"]
    checked(apply["kind"] == "UnresolvedMemberExpr", "layout painter")
    end = apply["range"]["end"]
    source = (ROOT / "src/editor/viewpoint.h").read_bytes()
    checked(source[end["offset"]:end["offset"]+end["tokLen"]] == b"paintWith", "layout painter")
    expect(unique(apply["inner"]), "layout")
    expect(pixels, "this.pixels")
    expect(body, "paintBody")
    rich, use, plain = native["inner"]
    expect(rich, ("this.body.operator bool",))
    draw, doc, cache, body = use["inner"]
    checked(draw.get("name") == "paintWith", "document painter")
    expect(doc, ("this.document",))
    expect(cache, ("&", "this.pixels"))
    expect(body, "paintBody")
    expect(plain, ("paintBody",))
    again, overlays = next_phase["inner"]
    expect(again, ("this.current", "frame"))
    draw, last = overlays["inner"]
    expect(draw, ("paintOverlays",))
    checked(early(last, None) == ("this.current", "frame"), "final validation")
    active, update = retry["inner"]
    expect(active, ("||", ("this.body.operator bool",), ("this.source.operator bool",)))
    expect(update, ((((("this.area",), "viewport"),), "update"),))
    return """Inductive Phase := Body | Overlay | Refresh.
Definition paint (before middle final active:bool) : list Phase :=
  let retry := if active then Refresh :: nil else nil in
  if before then Body :: (if middle then Overlay :: (if final then nil else retry)
                          else retry)
  else retry."""


def extract_frames():
    images = methods("storage/imagefiles.cpp", "Rendering::Render::Images", {
        "bind": 4, "forget": 1, "clear": 0, "storeDisplay": 3, "request": 5,
        "forDisplay": 6, "revalidate": 1, "retain": 2})
    view = methods("editor/viewpoint.h", "Rendering::Viewpoint",
                   {"revoke": 0, "prepare": 0, "current": 1, "present": 3})
    return "\n".join(["From Corelib Require Import Lists.ListDef.", "Require Import Kernel.",
                      image_program(images), retain_program(images["retain"]),
                      publication_program(view), paint_program(view["present"]), ""])
