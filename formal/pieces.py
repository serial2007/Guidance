"""Extract external reload's piece update, in pre- and post-edit coordinates."""
import json
import shlex
import subprocess
if __package__:
    from .viewport import ROOT, checked, expr, unique, strip
else:
    from viewport import ROOT, checked, expr, unique, strip


def definition(name):
    flags = shlex.split(subprocess.check_output(["pkg-config", "--cflags", "Qt6Widgets"], text=True))
    raw = subprocess.check_output([
        "clang++", "-std=c++20", "-fsyntax-only", "-I", str(ROOT/"src"), *flags,
        "-Xclang", "-ast-dump=json", "-Xclang", "-ast-dump-filter=SourceFormat::"+name,
        str(ROOT/"src/document/sourceformat.cpp")], text=True)
    while raw.strip():
        raw = raw.lstrip()
        node, end = json.JSONDecoder().raw_decode(raw)
        blocks = [c for c in node.get("inner", []) if c["kind"] == "CompoundStmt"]
        if blocks:
            return unique(blocks)["inner"]
        raw = raw[end:]
    raise ValueError(name)


def negative_branch(n):
    condition, ret = n["inner"]
    checked(n["kind"] == "IfStmt" and ret["kind"] == "ReturnStmt" and expr(ret["inner"][0]) is False,
            "batch abort")
    return strip(condition)


def differs(n):
    checked(n["kind"] == "CXXRewrittenBinaryOperator", "QStringView inequality")
    val, = n["inner"]
    outer, eq = expr(val)
    checked(outer == "!" and eq[0] == "operator==", "exact spelling comparison")
    return eq[1:]


def init(stmt):
    return [(v["name"], expr(v["inner"][0])) for v in stmt["inner"]]


def extract_pieces():
    valid, = definition("validSplice")
    tree = expr(valid["inner"][0])
    checks = []
    while tree[0] == "&&":
        _, tree, term = tree
        checks.insert(0, term)
    checks.insert(0, tree)
    checked(checks == [
        (">=", "c.before", "oldAt"), (">=", "c.after", "newAt"),
        (">=", "c.removed", "0"), (">=", "c.added", "0"),
        ("<=", "c.before", ("-", "before", "c.removed")),
        ("<=", "c.after", ("-", "after", "c.added")),
        ("==", ("-", "c.before", "oldAt"), ("-", "c.after", "newAt"))
    ], "monotonicity, extent and retained width")
    head, copy, cursors, loop, tail, swap, ok = definition("PieceText::applyChanges")
    checked(expr(negative_branch(head)) == ("||", ("!=", ("before.size",), "this.length"),
            (">", ("after.size",), ("max",))), "native lengths")
    checked(init(copy) == [("next", ("*", "this"))] and init(cursors) == [("oldAt", "0"), ("newAt", "0")],
            "private copy")
    checked(loop["kind"] == "CXXForRangeStmt" and init(loop["inner"][1])[0][1] == "changes"
            and loop["inner"][-2]["inner"][0]["name"] == "c", "ordered change list")
    bounds, value, change, old, new = loop["inner"][-1]["inner"]
    cond = negative_branch(bounds)
    a, b = cond["inner"]
    checked(cond["opcode"] == "||" and expr(a) == ("!", ("validSplice", "c", "oldAt", "newAt",
            "this.length", ("construct", "int", ("after.size",)))) and differs(b) ==
            (("before.sliced", "oldAt", ("-", "c.before", "oldAt")),
             ("after.sliced", "newAt", ("-", "c.after", "newAt"))), "kept prefix")
    checked(init(value) == [("replacement", ("after.sliced", "c.after", "c.added"))], "inserted units")
    test = negative_branch(change)
    equal, call = test["inner"]
    checked(test["opcode"] == "&&" and differs(equal) ==
            (("before.sliced", "c.before", "c.removed"), "replacement") and
            expr(call) == ("!", ("next.replace", "c.after", "c.removed", ("replacement.toString",))),
            "replace at the destination rank")
    checked(expr(old) == ("=", "oldAt", ("+", "c.before", "c.removed")) and
            expr(new) == ("=", "newAt", ("+", "c.after", "c.added")), "advance input and output separately")
    checked(differs(negative_branch(tail)) == (("before.sliced", "oldAt"), ("after.sliced", "newAt"))
            and expr(swap) == ("operator=", ("*", "this"), ("move", "next"))
            and ok["kind"] == "ReturnStmt" and expr(ok["inner"][0]) is True, "exact tail and final swap")
    # Input decoding maps any negative field to None. On nonnegative
    # operands, a <= length-n (signed C++) iff a+n <= length (unbounded).
    return """From Corelib Require Import Lists.ListDef.
Require Import EditRender IndexedRows Kernel.
Definition Delta := option (nat*nat*nat*nat).
Definition acceptsDelta x y a b n k oldSize newSize :=
  andb (andb (Nat.leb x a) (Nat.leb y b))
    (andb (andb (Nat.leb (a+n) oldSize) (Nat.leb (b+k) newSize))
          (Nat.eqb (a-x) (b-y))).
Fixpoint applyDeltas old new (allowed:Text->nat->nat->Text->bool)
      (ds:list Delta) x y live : option Text :=
  match ds with
  | [] => if sameText (skipn x old) (skipn y new) then Some live else None
  | None::_ => None
  | Some (a,b,n,k)::rest =>
    if acceptsDelta x y a b n k (length old) (length new) then
      if sameText (selected old x (a-x)) (selected new y (b-y)) then
        let v:=selected new b k in
        if sameText (selected old a n) v
        then applyDeltas old new allowed rest (a+n) (b+k) live
        else if allowed live b n v
             then applyDeltas old new allowed rest (a+n) (b+k) (splice live b n v)
             else None
      else None
    else None
  end.
Definition nativeBatchUpdate limit old new allowed ds live :=
  if andb (Nat.eqb (length old) (length live)) (Nat.leb (length new) limit)
  then applyDeltas old new allowed ds 0 0 live else None.
"""


def extract_reload(record):
    def body(name):
        fn = unique(x for x in record["inner"] if x.get("name") == name and x["kind"] == "CXXMethodDecl")
        return unique(x for x in fn["inner"] if x["kind"] == "CompoundStmt")["inner"]
    root, create = body("load")
    checked(init(root) == [("root", ("move", "body"))] and expr(create) ==
            ("install", "document", ("fields", ("root.original",), ("ownedText", ("move", "rich")),
             ("move", "root"), ("defaultValue", "QString"))), "opening snapshot")
    copy, choice, ending, cache, publish = body("reload")
    checked(init(copy) == [("next", "document.state")], "private reload")
    test, restore, update = choice["inner"]
    checked(expr(test) == ("&&", ("&&", "saved", ("operator==", ("saved.text",), "text")),
            ("operator==", ("saved.rich",), "rich")), "only the requested version")
    checked(tuple(map(expr, restore["inner"])) == (
        ("operator=", "next.spelling", "saved.spelling"),
        ("operator=", "next.content", ("saved.text",))), "version and root stay together")
    changed, patch = update["inner"]
    checked(differs(changed) == ("next.content", "text"), "unchanged root")
    diff, apply, text = patch["inner"]
    checked(init(diff) == [("changes", ("changes", "next.content", "text"))] and
            tuple(map(expr, apply["inner"])) == (
                ("!", ("next.spelling.applyChanges", "next.content", "text", "changes")),
                ("operator=", "next.spelling", ("construct", "SourceFormat::PieceText", "text"))) and
            expr(text) == ("operator=", "next.content", ("ownedText", "text")),
            "external text is authoritative")
    checked(expr(ending) == ("operator=", "next.endingBasis", ("if", "mixed", "next.content", ("rect",))) and
            expr(cache) == ("operator=", "next.cache", ("ownedText", "rich")) and
            expr(publish) == ("install", "document", ("move", "next")), "publish after both updates")
    return """
Record NativeRoot := rootState {
  content:Text; spelling:Text; cache:Text; endingBasis:Text
}.
Definition nativeLoad body rich := rootState body body rich [].
Definition nativeReload limit (old:NativeRoot) text rich (saved:option NativeRoot)
                        (mixed:bool) allowed ds :=
  let reuse:=match saved with
   | None => None
   | Some v => if sameText (content v) text then
                 if sameText (cache v) rich then Some v else None
               else None
   end in
  let '(next,tree):=match reuse with
   | Some v => (content v,spelling v)
   | None =>
      if sameText (content old) text then (content old,spelling old)
      else (text,match nativeBatchUpdate limit (content old) text allowed ds (spelling old) with
                 | Some output=>output
                 | None=>text
                 end)
   end in
  rootState next tree rich (if mixed then next else []).
"""
