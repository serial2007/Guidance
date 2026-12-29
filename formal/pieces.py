"""Extract external reload's piece update, in pre- and post-edit coordinates."""
import json
import shlex
import subprocess
if __package__:
    from .native import CLANG, declaration
    from .viewport import ROOT, checked, expr, unique, strip
else:
    from native import CLANG, declaration
    from viewport import ROOT, checked, expr, unique, strip


def definition(name):
    flags = shlex.split(subprocess.check_output(["pkg-config", "--cflags", "Qt6Widgets"], text=True))
    raw = subprocess.check_output([
        *CLANG, "-fsyntax-only", "-I", str(ROOT/"src"), *flags,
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
    op, a, b = expr(n)
    checked(op == "operator!=", "exact spelling comparison")
    return (a, b)


def init(stmt):
    return [(v["name"], expr(v["inner"][0])) for v in stmt["inner"]]


def body(fn):
    return unique(x for x in fn["inner"] if x["kind"]=="CompoundStmt")["inner"]


def result(stmt):
    checked(stmt["kind"] == "ReturnStmt", "return expression")
    return expr(stmt["inner"][0])


def consumer(n, arguments):
    call = strip(n)
    function, *args, callback = call["inner"]
    checked(call["kind"] == "CallExpr" and expr(function) == "visitChanges"
            and list(map(expr, args)) == arguments, "shared delta traversal")
    ret, = body(strip(callback))
    return result(ret)


def extract_pieces(edit):
    valid, = body(declaration("TextDiff::detail::validSplice"))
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
    visit = declaration("TextDiff::visitChanges")
    generic = unique(n for n in visit["inner"] if n["kind"]=="FunctionDecl" and
                     not any(c.get("kind")=="TemplateArgument" for c in n["inner"]))
    limit, head, cursors, loop, tail = body(generic)
    checked(init(limit)==[("limit",("max",))] and expr(negative_branch(head)) ==
            ("||", (">", ("before.size",), "limit"), (">", ("after.size",), "limit")), "index limits")
    checked(init(cursors)==[("oldAt","0"),("newAt","0")], "original and candidate frontiers")
    checked(loop["kind"] == "CXXForRangeStmt" and init(loop["inner"][1])[0][1] == "changes"
            and loop["inner"][-2]["inner"][0]["name"] == "c", "ordered change list")
    bounds, write, old, new = loop["inner"][-1]["inner"]
    checked(expr(negative_branch(bounds)) == ("||", ("!", ("validSplice", "c", "oldAt", "newAt",
            ("construct", "int", ("before.size",)), ("construct", "int", ("after.size",)))),
            ("operator!=", ("before.sliced", "oldAt", ("-", "c.before", "oldAt")),
             ("after.sliced", "newAt", ("-", "c.after", "newAt")))), "kept prefix")
    checked(expr(negative_branch(write)) == ("!", ("consume", "c", ("after.sliced", "c.after", "c.added"))),
            "inserted units")
    checked(expr(old) == ("=", "oldAt", ("+", "c.before", "c.removed")) and
            expr(new) == ("=", "newAt", ("+", "c.after", "c.added")), "advance both cursors")
    checked(result(tail) == ("operator==", ("before.sliced", "oldAt"), ("after.sliced", "newAt")),
            "complete tail")
    head, copy, checked_call, abort, swap, done = definition("PieceText::applyChanges")
    checked(expr(negative_branch(head)) == ("!=", ("before.size",), "this.length")
            and init(copy) == [("next", ("*", "this"))], "private root")
    var, = checked_call["inner"]
    checked(var["name"] == "ok" and consumer(var["inner"][0],["before","after","changes"]) ==
            ("||", ("operator==", ("before.sliced", "c.before", "c.removed"), "replacement"),
             ("next.replace", "c.after", "c.removed", ("replacement.toString",))), "destination rank")
    checked(expr(negative_branch(abort)) == ("!", "ok") and
            expr(swap) == ("operator=", ("*", "this"), ("move", "next"))
            and result(done) is True, "private root publication")
    staged, = body(unique(f for f in edit["inner"] if f.get("name") == "stageRanges"))
    assign = strip(staged["inner"][0])
    valid_flag, call = assign["inner"]
    checked(staged["kind"] == "ReturnStmt" and assign["opcode"] == "=" and
            expr(valid_flag) == "this.valid" and
            consumer(call,[("this.read",),"proposal","ranges"]) ==
            ("this.replace", "c.before", "c.removed", "value", "default"), "original rank")
    # Input decoding maps any negative field to None. On nonnegative
    # operands, a <= length-n (signed C++) iff a+n <= length (unbounded).
    return """From Corelib Require Import Lists.ListDef.
Require Import EditRender IndexedRows Kernel Native.
Definition Delta := option (nat*nat*nat*nat).
Definition acceptsDelta x y a b n k oldSize newSize :=
  andb (andb (Nat.leb x a) (Nat.leb y b))
    (andb (andb (Nat.leb (a+n) oldSize) (Nat.leb (b+k) newSize))
          (Nat.eqb (a-x) (b-y))).
Fixpoint stageRanges old new (allow:nat->nat->bool) (ds:list Delta) x y output : option Text :=
  match ds with
  | [] => if sameText (skipn x old) (skipn y new)
          then nativeCommit old (Some (x,output)) else None
  | None::_=>None
  | Some (a,b,n,k)::rest =>
    if acceptsDelta x y a b n k (length old) (length new) then
      if sameText (selected old x (a-x)) (selected new y (b-y)) then
        if allow a n then
          match nativeReplace old (Some (x,output)) (Some a) (Some n) (selected new b k) with
          | None => None
          | Some (next,partial) => stageRanges old new allow rest next (b+k) partial
          end
        else None
      else None
    else None
  end.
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
