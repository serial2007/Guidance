"""Lower raw fence state lookup and the window-prefix loop.

Probe counts exclude null children. PrefixProgram observes a memo at entry.
A miss fills the slot after its last read; the write does not change that
query's returned path. Prefix.learned checks the write separately. The
signed marker is observed by kind and width, relative to the subtree root.
"""
if __package__:
    from .frames import methods, init, expect, returned, early, arrow, checked
    from .viewport import expr
else:
    from frames import methods, init, expect, returned, early, arrow, checked
    from viewport import expr


def lanes(loop):
    begin, _, end, step, block = loop["inner"]
    expect(init(begin, "i"), "0")
    expect(end, ("<", "i", "2"))
    expect(step, ("++", "i"))
    return block["inner"]


def atoms(m):
    source, _, _, _, _, read, stop, marker, bare = m["classify"]
    expect(init(source, "s"), ("this.view",))
    expect(init(read, "fence"), ("read", "s"))
    checked(early(stop, None) == ("!", "fence.marker"), "non-marker")
    expect(marker, ("=", "this.marker", "fence.marker"))
    kind = ("<", "this.marker", "0")
    gate, put = bare["inner"]
    expect(gate, "fence.bare")
    expect(put, ("=", ("operator[]", "this.firstBare", kind),
                 ("=", ("operator[]", "this.widest", kind), ("qAbs", "this.marker"))))
    _, _, _, _, _, flag, loop, out = m["operator+"]
    expect(flag, ("=", "out.marker", ("if", "this.marker", "this.marker", "b.marker")))
    wide, first = lanes(loop)
    def lane(name):
        return ("operator[]", name, "i")
    expect(wide, ("=", lane("out.widest"), ("construct", "int",
                  ("longestCloser", lane("this.widest"), lane("b.widest")))))
    expect(first, ("=", lane("out.firstBare"),
                   ("if", lane("this.firstBare"), lane("this.firstBare"), lane("b.firstBare"))))
    returned(out, "out")
    close, = m["closes"]
    returned(close, ("&&", "incoming", ("closerHere", ("operator[]", "this.widest",
                     ("<", "incoming", "0")), ("qAbs", "incoming"))))
    enter, leave = m["consume"]
    idle = ("construct", "Path", ("fields", "fieldDefault", "fieldDefault"))
    opened = ("construct", "Path", ("fields", "this.marker", "row"))
    checked(early(enter, ("if", "this.marker", opened, idle)) == ("!", "incoming.marker"), "open")
    returned(leave, ("if", ("this.closes", "incoming.marker"), idle, "incoming"))


def memo(m):
    equivalent, = m["equivalent"]
    returned(equivalent, ("&&", ("==", "a.marker", "b.marker"),
                                ("operator==", "a.firstBare", "b.firstBare")))
    stop, kind, out, later, rebase, ret = m["lookup"]
    checked(early(stop, "in") == ("||", ("!", "s.marker"),
            ("&&", "in.marker", ("!", ("s.closes", "in.marker")))), "transparent prefix")
    expect(init(kind, "kind"), ("<", "in.marker", "0"))
    first = ("subscript", "this.leading", "kind")
    exact = ("operator[]", "this.active", "kind")
    width = (("qAbs", "in.marker"), ("operator[]", "s.firstBare", "kind"))
    expect(init(out, "out"), ("if", "in.marker", first, "this.idle"))
    test, body = later["inner"]
    expect(test, (">", *width))
    miss, hit = body["inner"]
    checked(early(miss, ("fields", "0", "Unknown")) ==
            ("!=", (exact, "input"), "in.marker"), "width key")
    expect(hit, ("operator=", "out", (exact, "result")))
    returned(ret, "out")
    undo, tag, save = m["remember"]
    for item, op in [(rebase, "+="), (undo, "-=")]:
        guard, shift = item["inner"]
        expect(guard, (">=", "out.opener", "0"))
        expect(shift, (op, "out.opener", "first"))
    expect(init(tag, "kind"), ("<", "in.marker", "0"))
    no_marker, idle, choose = save["inner"]
    expect(no_marker, ("!", "in.marker"))
    expect(idle, ("operator=", "this.idle", "out"))
    test, short, long = choose["inner"]
    expect(test, ("<=", *width))
    expect(short, ("operator=", first, "out"))
    expect(long, ("operator=", exact, ("fields", "in.marker", "out")))

    # Crucially no recursive call is permitted under pull.
    clear, guard, middle, combine, prime, loop = m["rebuild"]
    expect(clear, ("operator=", ("*", "this"), ("fields", *["fieldDefault"]*3)))
    checked(early(guard, None) == ("!", "n.total.marker"), "no marks")
    expect(init(middle, "row"), ("if", "n.left", "n.left.size", "0"))
    left, stop, pivot, right = init(combine, "combine")["inner"][-1]["inner"]
    expect(init(left, "before"), ("if", "n.left", ("n.left.memo.lookup", "n.left.total", "in", "0"), "in"))
    checked(early(stop, "before") == ("!", ("before.known",)), "unresolved child")
    expect(init(pivot, "next"), ("n.value.consume", "before", "row"))
    returned(right, ("if", "n.right",
                     ("n.right.memo.lookup", "n.right.total", "next", ("+", "row", "1")), "next"))
    expect(prime, ("=", "this.idle", ("combine", ("fields",))))
    length, branch = lanes(loop)
    expect(init(length, "width"), ("subscript", "n.total.firstBare", "i"))
    cond, fill = branch["inner"]
    expect(cond, "width")
    expect(fill, ("=", ("subscript", "this.leading", "i"),
                  ("combine", ("fields", ("if", "i", ("-", "width"), "width")))))


def window(m):
    stop, mid, left, here, right = m["slice"]
    checked(early(stop, None) == ("||", ("||", ("!", ("t.operator bool",)),
            (">=", "start", "end")), ("<=", ("+", "start", arrow("t", "size")), "first")),
            "subtree exclusion")
    expect(init(mid, "row"), ("+", "start", ("count", arrow("t", "left"))))
    expect(left, ("slice", arrow("t", "left"), "start", "first", "end", "visit"))
    include, emit = here["inner"]
    expect(include, ("&&", (">=", "row", "first"), ("<", "row", "end")))
    expect(emit, ("visit", "row", arrow("t", "value")))
    expect(right, ("slice", arrow("t", "right"), ("+", "row", "1"), "first", "end", "visit"))
    build, bad, state, entry, owner, reserve, visit, run, finish, ret = m["fenceWindow"]
    expect(init(build, "result"), ("defaultValue", "FenceWindow"))
    checked(early(bad, "result") == ("||", ("||", ("<", "first", "0"), ("<", "end", "first")),
            (">", "end", ("this.rows",))), "window bounds")
    expect(init(state, "state"), ("this.prefixState", "first", "result.prefixNodes"))
    expect(entry, ("operator=", "result.entry", ("describe", "state")))
    expect(init(owner, "owner"), ("if", "state.marker", ("this.id", "state.opener"), "0"))
    expect(reserve, ("result.rows.reserve", ("-", "end", "first")))
    step, role, opened, store, closed, update, charge = init(visit, "visit")["inner"][-1]["inner"]
    expect(init(step, "next"), ("value.consume", "state", "i"))
    expect(init(role, "role"), ("if", "state.marker", ("if", "next.marker", "Code", "Close"),
                                ("if", "next.marker", "Open", "Prose")))
    gate, assign = opened["inner"]
    expect(gate, ("==", "role", "Open"))
    expect(assign, ("=", "owner", "value.id"))
    expect(store, ("result.rows.append", ("construct", "FenceRow", ("fields", "role",
                   ("if", "state.marker", "state.opener", "next.opener"), "value.id", "owner"))))
    ended, clear = closed["inner"]
    expect(ended, ("!", "next.marker"))
    expect(clear, ("=", "owner", "0"))
    expect(update, ("operator=", "state", "next"))
    expect(charge, ("++", "result.visited"))
    when, walk = run["inner"]
    expect(when, ("<", "first", "end"))
    expect(walk, ("slice", "this.tree", "0", "first", "end", "visit"))
    expect(finish, ("operator=", "result.exit", ("describe", "state")))
    returned(ret, "result")


def extract_prefix():
    path = "editor/semanticlines.h"
    atoms(methods(path, "Logical::SemanticDetail::Lines",
                  {"closes": 1, "consume": 2, "operator+": 1, "classify": 0}))
    memo(methods(path, "Logical::SemanticDetail::Transitions",
                 {"equivalent": 2, "lookup": 3, "remember": 4, "rebuild": 1}))
    m = methods(path, "Logical::SemanticLines",
                {"advance": 4, "prefixState": 2, "slice": 5, "fenceWindow": 2})
    window(m)
    stop, visit, read, hit, middle, left, pivot, right, remember, ret = m["advance"]
    checked(early(stop, "in") == ("!", ("t.operator bool",)), "null child")
    expect(visit, ("++", "visited"))
    cache, total = arrow("t", "memo"), arrow("t", "total")
    expect(init(read, "cached"), ((cache, "lookup"), total, "in", "first"))
    checked(early(hit, "cached") == ("cached.known",), "memo hit")
    expect(init(middle, "row"), ("+", "first", ("count", arrow("t", "left"))))
    expect(init(pivot, "next"), ((arrow("t", "value"), "consume"), "before", "row"))
    expect(remember, ((cache, "remember"), total, "in", "first", "out"))
    returned(ret, "out")

    def descent(value):
        call, target, state, origin, cost = value
        checked((call, cost) == ("advance", "visited"), "count both subtrees")
        child = {arrow("t", "left"): "l", arrow("t", "right"): "r", "node.left": "l"}[target]
        incoming = {"in": "c", "state": "c", "next": "(consume (fst a) row x)"}[state]
        rank = {"first": "base", ("+", "row", "1"): "(S row)"}[origin]
        return f"advance {child} {rank} {incoming}"

    a = descent(expr(init(left, "before")))
    b = descent(expr(init(right, "out")))
    state, start, loop, result = m["prefixState"]
    expect(init(state, "state"), ("defaultValue", "Path"))
    expect(init(start, "first"), "0")
    returned(result, "state")
    top, _, cond, _, block = loop["inner"]
    expect(init(top, "node"), ("this.tree.get",))
    expect(cond, ("&&", "node", ("<", "first", "end")))
    visit, mid, branch, take, consume, forward, down = block["inner"]
    expect(visit, ("++", "visited"))
    expect(init(mid, "row"), ("+", "first", ("count", "node.left")))
    test, go = branch["inner"]
    op, limit, rank = expr(test)
    checked((limit, rank) == ("end", "row"), "cut at prefix end")
    comp = {"<=": "Nat.leb", "<": "Nat.ltb"}[op]
    move, jump = go["inner"]
    expect(move, ("=", "node", ("node.left.get",)))
    checked(jump["kind"] == "ContinueStmt", "prefix descent")
    assign, cursor, transition = expr(take)
    checked((assign, cursor) == ("operator=", "state"), "prefix state")
    step = descent(transition)
    expect(consume, ("operator=", "state", ("node.value.consume", "state", "row")))
    expect(forward, ("=", "first", ("+", "row", "1")))
    expect(down, ("=", "node", ("node.right.get",)))
    return f"""From Corelib Require Import Lists.ListDef.
Require Import IndexedRows Prefix.
Fixpoint advance t base c : (Cursor*nat) :=
  match t with
  | Empty=>(c,0)
  | Branch l x r m=>
    match lookup (rows t) m base c with
    | Some out=>(out,1)
    | None=>
      let row:=base+length (rows l) in
      let a:={a} in
      let b:={b} in
      (fst b,S (snd a+snd b))
    end
  end.
Fixpoint prefix t n base c : (Cursor*nat) :=
  match t,n with
  | Empty,_ | _,0 => (c,0)
  | Branch l x r m,S k =>
    let mid:=length (rows l) in
    if {comp} (S k) mid then
      let a:=prefix l (S k) base c in (fst a,S (snd a))
    else
      let a:={step} in
      let row:=base+mid in
      let b:=prefix r (k-mid) (S row) (consume (fst a) row x) in
      (fst b,S (snd a+snd b))
  end.
"""
