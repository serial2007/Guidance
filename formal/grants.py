"""Extract Edit's frontiers, literal proposal and recovery write path.

The source builder and the piece index are different projections of one
authorized replacement. The geometry and semantic facts used to issue
those grants are not inferred by this importer.
"""
if __package__:
    from .native import checked, declaration
    from .viewport import expr, unique
else:
    from native import checked, declaration
    from viewport import expr, unique


def statements(f, name):
    fn = unique(x for x in f["inner"] if x.get("name") == name)
    if fn["kind"] == "FunctionTemplateDecl":
        fn = unique(x for x in fn["inner"] if x["kind"] == "CXXMethodDecl")
    return unique(x for x in fn["inner"] if x["kind"] == "CompoundStmt")["inner"]


def result(stmt):
    checked(stmt["kind"] == "ReturnStmt", "function return")
    return expr(stmt["inner"][0])


def var(stmt, key):
    local, = stmt["inner"]
    checked(local["name"] == key, key)
    return local["inner"][0]


def guard(stmt, ret=False):
    condition, done = stmt["inner"]
    checked(stmt["kind"] == "IfStmt" and result(done) == ret, "branch return")
    return expr(condition)


def literal(edit):
    repeated, mark, identical, missing, multi, one, other = statements(edit, "stageProposal")
    invalidate = ("=", "this.valid", False)
    checked(guard(repeated, invalidate) == ("||","this.staged",
            ("&&",(">=","this.rawLength","0"),("!=",("proposal.size",),"this.rawLength"))) and expr(mark) == ("=", "this.staged", True)
            and guard(identical, "this.valid") == ("&&", ("!", "version"),
                ("operator==", "proposal", ("this.read",))) and
            guard(missing, invalidate) == ("||", ("!", "this.valid"), ("this.grants.isEmpty",)),
            "proposal preconditions")
    checked(guard(multi, ("this.stageRanges", "proposal", "this.rawRanges")) ==
            (">", ("this.rawRanges.size",), "1") and result(other) ==
            ("this.stageRanges", "proposal", ("changes", ("this.read",), "proposal")),
            "all multiple replacements use the same traversal")
    condition, block = one["inner"]
    pair, limit, size, snapshots, outside, returned = block["inner"]
    fields, = pair["inner"]
    checked(expr(condition) == ("==", ("this.grants.size",), "1")
            and fields["kind"] == "DecompositionDecl" and expr(fields["inner"][0]) == ("this.grants.front",)
            and [n["name"] for n in fields["inner"][1:]] == ["first","last"], "single grant")
    old_size = ((("this.read",),"size"),)
    checked(guard(limit, invalidate) == (">", "last", old_size)
            and expr(var(size, "tail")) == ("-",old_size,"last")
            and [(n["name"],expr(n["inner"][0])) for n in snapshots["inner"]]
            == [("old", ("this.read",)), ("next", "proposal")], "tail coordinate")
    checked(guard(outside, invalidate) == ("||", ("||", ("<", ("next.size",), ("+", "first", "tail")),
                ("operator!=", ("old.first", "first"), ("next.first", "first"))),
                ("operator!=", ("old.last", "tail"), ("next.last", "tail"))) and
            result(returned) == ("this.replace", "first", ("-", "last", "first"),
                ("next.sliced", "first", ("-", ("-", ("next.size",), "first"), "tail")), "version"),
            "only the middle of a proposal may reach replace")


def extract_gaps(edit):
    writer = declaration("SourceEdit::GapWriter", complete=True)
    valid, removed, base, admit, old, part, store, ok = statements(writer, "append")
    checked(guard(valid) == ("||", ("||", ("<", "grant.first", "0"), ("<", "grant.last", "grant.first")),
            (">", "grant.last", ("this.original.size",))) and
            expr(var(removed, "removed")) == ("-", "grant.last", "grant.first") and
            expr(var(base, "base")) == ("-", ("this.pieces.size",),
                ("-", ("this.original.size",), "grant.first")), "private piece coordinates")
    checked(guard(admit) == ("||", ("!", ("spliceable", ("this.pieces.size",), "base", "removed",
            ("value.size",), ("max",))), ("!", ("this.builder.replace", "grant.first", "removed",
            "value", "default"))) and result(ok) is True, "gap must use the checked builder")
    checked(expr(var(old,"old")) == ("this.original.sliced","grant.first","removed")
            and expr(var(part,"part")) == ("middle","old","value"), "storage-only trim")
    test, writes = store["inner"]
    offset, inserted, splice, receipt = writes["inner"]
    checked(expr(test) == ("||", "part.removed", "part.added")
            and expr(var(offset,"at")) == ("construct","int",("+","base","part.after"))
            and expr(var(inserted,"insert")) == ("value.mid","part.after","part.added")
            and expr(splice) == ("this.pieces.splice","at",("construct","int","part.removed"),"insert") and
            expr(receipt) == ("this.changes.append",("fields",("construct","int",("+","grant.first",
                "part.before")),("construct","int","part.removed"),"at",("construct","int","part.added"))),
            "storage trim and receipt")
    assertion, inputs, transaction, prepare, output, loop, stage, finish = statements(edit,"publishGaps")
    checked(assertion["inner"][0]["kind"] == "StaticAssertDecl" and
            expr(var(inputs, "inputs")) == ("defaultValue", "QList<Input>") and
            list(map(expr, var(transaction,"edit")["inner"])) ==
                ["document", "origins", "size", "map", ("&", "inputs")] and
            expr(prepare) == ("edit.prepareSpelling",) and list(map(expr,var(output,"writer")["inner"])) ==
            [("edit.read",), "edit.spelling", "edit.applied", "edit.builder"], "one source builder")
    pre, payload, record = loop["inner"][-1]["inner"]
    checked(loop["kind"] == "CXXForRangeStmt" and
            expr(loop["inner"][1]["inner"][0]["inner"][0]) == ("as_const","inputs") and
            guard(pre) == ("!", ("edit.current", True)) and
            expr(var(payload,"value")) == ("if", ("input.annotation.operator bool",),
                (("operator->","input.annotation"),"source"), ("spell","input")) and
            guard(record) == ("!", ("writer.append", "input.grant", "value")) and
            expr(stage) == ("=", "edit.staged", True) and
            result(finish) == ((("move","edit"),"commit"),("move","rich")), "ordered gap publication")

    # Preserve the distinction between annotation and callback. The
    # iterated gap is already frozen, and neither arm can give it a new cut.
    return """From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Native Pieces MiddleProgram WriteState WriteExec.
Record Input := input {
  first:nat; past:nat; annotation:option Text; spelled:Text; current:Live
}.
Definition value i :=
 match annotation i with Some source=>source | None=>spelled i end.
Definition pieceBase original total a := total-(original-a).
Definition trim (piece:Text) args base a old wire :=
 let '(l,n,r,k):=middle old wire in
 if orb (negb (Nat.eqb n 0)) (negb (Nat.eqb k 0)) then
   (splice piece (base+r) n (selected wire r k),
    args++[Some (a+l,base+r,n,k)])
 else (piece,args).
Fixpoint assemble capacity ticket doc (xs:list Input) cursor (front piece:Text) notes :=
 match xs with
 | []=>Some (draft ticket doc true true (Some (cursor,front)) piece notes)
 | i::rest=>
   let original:=content doc in
   let a:=first i in let z:=past i in let v:=value i in
   if negb (isCurrent (touch ticket doc) true true (current i)) then None else
   if orb (Nat.ltb z a) (Nat.ltb (length original) z) then None else
   let n:=z-a in let base:=pieceBase (length original) (length piece) a in
   if negb (spliceable (length piece) base n (length v) capacity) then None else
   match nativeReplace original (Some (cursor,front)) (Some a) (Some n) v with
   | None=>None
   | Some (next,output)=>
     let '(changed,receipts):=trim piece notes base a (selected original a n) v in
     assemble capacity ticket doc rest next output changed receipts
   end
 end.
Definition publishGaps capacity ceiling repair r ticket doc xs rich :=
 match assemble capacity ticket doc xs 0 [] (spelling doc) [] with
 | None=>None
 | Some tx=>Some (doCommit ceiling repair r tx rich)
 end.
"""


def extract_grants(edit):
    literal(edit)
    loop, checks, *_ = statements(edit, "replace")
    test, advance = map(expr, loop["inner"])
    grant = ("this.grants.at","this.index")
    checked(loop["kind"] == "WhileStmt" and test == ("&&", ("<", "this.index", ("this.grants.size",)),
            ("||", ("<", (grant,"last"),"pos"), ("&&", (">","count","0"), ("==",(grant,"last"),"pos"))))
            and advance == ("++", "this.index"), "moving grant frontier")
    checked(guard(checks, ("=", "this.valid",False)) == ("||", ("||",
            ("||", ("!", "this.valid"), (">=", "this.index", ("this.grants.size",))),
            ("!", ((grant,"permits"), "pos", "count"))),
            ("!", ("this.builder.replace","pos","count","value","version"))),
            "grant validation before replacement")
    return """From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Native Operations IndexedRows.
Definition passed g a n :=
  orb (Nat.ltb (hi g) a) (andb (Nat.ltb 0 n) (Nat.eqb (hi g) a)).
Fixpoint seekGrant gs a n :=
  match gs with
  | []=>[]
  | g::rest=> if passed g a n then seekGrant rest a n else gs
  end.
Definition within gs a n :=
  match seekGrant gs a n with
  | []=>false
  | g::_=>permits (lo g) (hi g) a n
  end.
Definition proposeOne (s v:Text) first last :=
  if Nat.ltb (length s) last then None else
  let tail:=length s-last in
  if Nat.ltb (length v) (first+tail) then None else
  if sameText (firstn first s) (firstn first v) then
    if sameText (skipn (length s-tail) s) (skipn (length v-tail) v) then
      let n:=last-first in
      if within [grant first last] first n then
        nativeCommit s (nativeReplace s (Some (0,[])) (Some first) (Some n)
                        (selected v first (length v-first-tail)))
      else None
    else None
  else None.
"""


def extract_origins(edit):
    ctor = unique(f for f in edit["inner"] if f["kind"]=="CXXConstructorDecl"
                  and "Origins" in f["type"]["qualType"])
    code = unique(c for c in ctor["inner"] if c["kind"]=="CompoundStmt")["inner"]
    source, before, verify, raw, _, _, _, _, _, _, initial, closure, visit, final, bind, _ = code
    direct = ("&&", ("!", "map"), ("!", "recovery"))

    def invalid(n):
        test, stop = n["inner"]
        mark, result = stop["inner"]
        checked(expr(mark) == ("=", "this.valid",False) and result["kind"]=="ReturnStmt"
                and not result.get("inner"), "retire invalid plan")
        return expr(test)

    checked(expr(var(source,"source")) == ("this.read",) and expr(var(before,"before")) == "origins.text"
            and invalid(verify) == ("||", ("<","currentLength","0"),
                ("&&",direct,("operator!=","before","source"))) and
            tuple(map(expr,raw["inner"])) == (direct,("=","this.rawLength","currentLength")),
            "source identity and expected length")
    checked([(v["name"],expr(v["inner"][0])) for v in initial["inner"]] == [("x","0"),("y","0")],
            "initial cursor coordinates")
    fn = var(closure,"authorize")
    skip, issue, indexed, left, lcut, first, last, right, rcut, fcut, zcut, *_ = fn["inner"][-1]["inner"]
    checked(expr(var(left, "left")) == ("if", "x", ("operator()", "locate", ("-", "x", "1")), ("-", "1"))
            and expr(var(right, "right")) == ("if", ("<", "end", ("before.size",)),
                ("operator()", "locate", "end"), ("construct", "int", ("source.size",))),
            "anchors for retained neighbours")
    checked(expr(var(first,"first"))==("if",("&&","recovery",("<","x",("before.size",))),
            ("operator()","locate","x"),("-","1")) and
            expr(var(last,"last"))==("if",("&&","recovery",(">","end","x")),
            ("operator()","locate",("-","end","1")),("-","1")), "selected anchors")
    for cut, name, side in ((lcut, "left", "last"), (rcut, "right", "first"),
                            (fcut, "first", "first"), (zcut, "last", "last")):
        predicate, update = cut["inner"]
        checked(expr(predicate) == ("&&", "map", (">=", name, "0")) and
                expr(update) == ("=", name, (("map.token", name), side)),
                "exact edge of the selected or retained source spelling")
    same, nothing = skip["inner"]
    checked(expr(same) == ("&&", ("==","x","end"), ("==","y","newEnd")) and
            nothing["kind"]=="ReturnStmt" and not nothing.get("inner"), "zero-length change")
    cond, grant = issue["inner"]
    append, delta, done = grant["inner"]
    checked(expr(cond) == (">=","this.rawLength","0") and expr(append) ==
            ("this.grants.append", ("fields","x","end")) and expr(delta) ==
            ("this.rawRanges.append", ("fields","x",("-","end","x"),"y",("-","newEnd","y")))
            and done["kind"]=="ReturnStmt", "exact gap and grant")
    it, empty, test, step, iteration = visit["inner"]
    checked(expr(var(it,"it")) == ("origins.runs.begin",) and not empty and
            tuple(map(expr,test["inner"][:2]))==("operator!=","it") and
            test["inner"][2]["kind"]=="CXXNullPtrLiteralExpr" and
            expr(step)==("operator++","it"), "in-order retained runs")
    run, check, record, hidden, x, y = iteration["inner"]
    checked(expr(var(run,"run")) == ("operator*","it") and invalid(check) ==
            ("||", ("!",("permits","x",("before.size",),"run.original","run.length")),
                   ("!",("permits","y","currentLength","run.start","run.length"))),
            "both retained extents")
    checked(expr(record)==("operator()","authorize","run.original","run.start")
            and expr(hidden["inner"][0]) == ("&&","recovery","map") and
            expr(x)==("=","x",("+","run.original","run.length")) and
            expr(y)==("=","y",("+","run.start","run.length")) and
            expr(final)==("operator()","authorize",("before.size",),"currentLength"),"advance and tail")
    return """From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations IndexedRows.
Record Retained := run { original:nat; destination:nat; width:nat }.
Definition issueGap x y a b tail :=
  if andb (Nat.eqb x a) (Nat.eqb y b) then tail else grant x a::tail.
Fixpoint gaps n m x y runs : option (list Grant) :=
  match runs with
  | [] => if andb (Nat.leb x n) (Nat.leb y m)
          then Some (issueGap x y n m []) else None
  | run a b k::more =>
    if andb (permits x n a k) (permits y m b k) then
      match gaps n m (a+k) (b+k) more with
      | Some rest=>Some (issueGap x y a b rest)
      | None=>None end
    else None
  end.
Definition rawGrants src basis (target:Text) size runs :=
  match size with
  | None=>None
  | Some m=>if sameText basis src then
              if Nat.eqb (length target) m then gaps (length basis) m 0 0 runs else None
             else None
  end.
"""


def extract_binding(edit):
    ctor = unique(f for f in edit["inner"] if f["kind"] == "CXXConstructorDecl"
                  and "Origins" in f["type"]["qualType"])
    code = unique(c for c in ctor["inner"] if c["kind"] == "CompoundStmt")["inner"]
    actions=var(code[11],"authorize")["inner"][-1]["inner"]
    indexed,proposal=actions[2],actions[11]
    gate,lookup=indexed["inner"]
    checked(expr(gate)==("&&",("&&","map",("!",("map.owners.isEmpty",)),),
             ("operator==","map.plain","before")),"only an owner in the current coordinate space")
    owner,found=lookup["inner"]
    checked(expr(var(owner,"owner"))==("map.ownerAt","x","end") and
            expr(found["inner"][0])==("owner.operator bool",),"existing indexed owner")
    interval,both,done=found["inner"][1]["inner"]
    key=("operator->","owner")
    checked(expr(var(interval,"interval"))==("fields",(key,"first"),(key,"second")) and
            done["kind"]=="ReturnStmt","exclusive old interval")
    checked([expr(n) for n in both["inner"]]==["recovery",("recovery.append",("fields",
        ("fields","x",("-","end","x"),"y",("-","newEnd","y")),("-","1"),("-","1"),"interval",
        ("defaultValue","std::shared_ptr<const SourceFormat::OriginRuns::Writeback>"),True)),
        ("this.grants.append","interval")],"same grant for normal and recovery publication")
    checked(expr(proposal["inner"][0]) == "recovery", "recovery draft")
    _, bounds, add, done = proposal["inner"][1]["inner"]
    checked(expr(var(bounds, "bounds")) == ("recover", "left", "right", "first", "last",
            ("&&", "x", ("<", "left", "0")), "rebase") and done["kind"] == "ReturnStmt",
            "visible cut")
    checked(expr(add) == ("recovery.append", ("fields", ("fields", "x", ("-", "end", "x"),
            "y", ("-", "newEnd", "y")), "first", "last", "bounds",
            ("defaultValue", "std::shared_ptr<const SourceFormat::OriginRuns::Writeback>"),"fieldDefault")),
            "pending visible input")
    hidden = code[12]["inner"][-1]["inner"][3]
    note, = hidden["inner"][1]["inner"]
    get, test, use = note["inner"]
    l, r = [(("operator->", "note"), field) for field in ("first", "last")]
    checked(expr(hidden["inner"][0]) == ("&&", "recovery", "map") and
            expr(var(get, "note")) == ("it.annotation",) and
            expr(test) == ("&&", ("note.operator bool",), ("<=", r, ("source.size",))) and
            expr(unique(use["inner"])) == ("recovery.append", ("fields", ("fields", "run.original",
            "0", "run.start", "0"), ("-", "1"), ("-", "1"), ("fields", l, r), "note","fieldDefault")),
            "annotation attached to a surviving occurrence")
    checked(tuple(map(expr,code[14]["inner"])) == ("recovery", ("bindRecovery", "source", ("*", "recovery"))),
            "all bounds settled after final visible gap")

    leading, trailing, pair = statements(edit, "recover")
    known, missing = leading["inner"]
    use, move, fallback = unique(missing["inner"])["inner"]
    end, update = trailing["inner"]
    checked(expr(known) == ("||", "rebase", "missingLeft") and expr(use) == (">=", "first", "0")
            and expr(move) == ("=", "left", ("-", "first", "1")) and
            guard(fallback, ("fields", "right", "right")) == "missingLeft" and
            expr(end) == ("||", "rebase", ("<", "right", "0")) and
            expr(update) == ("=", "right", ("if", (">=", "last", "0"), ("+", "last", "1"),
                                             ("+", "left", "1"))) and
            result(pair) == ("fields", ("+", "left", "1"), "right"), "missing edges")

    top, reverse, bottom, forward = statements(edit, "bindRecovery")
    start, _, cond, advance, loop = reverse["inner"]
    checked(expr(var(top,"ceiling")) == ("source.size",) and expr(var(start,"it")) == ("inputs.rbegin",)
            and expr(cond) == ("operator!=", "it", ("inputs.rend",)) and expr(advance) == ("operator++", "it"),
            "right bound propagated from end")
    note, fixed, free = unique(loop["inner"])["inner"]
    item = ("operator->", "it")
    first, last = [((item,"grant"), field) for field in ("first", "last")]
    checked(expr(note) == (((item, "annotation"), "operator bool"),) and
            expr(unique(fixed["inner"])) == ("=", "ceiling", first) and
            list(map(expr, free["inner"][:-1])) ==
              [("=", x, ("qBound", ("construct", "qsizetype", "0"), x, "ceiling")) for x in (first,last)],
            "both endpoints before next annotation")
    mark,owner=free["inner"][-1]["inner"]
    checked(expr(mark)==(item,"completeOwner") and expr(owner)==("=","ceiling",first),
            "propagate the clipped start to earlier gaps")
    alias, guard_, keep = forward["inner"][-1]["inner"]
    checked(expr(var(bottom,"floor")) == "0" and forward["kind"] == "CXXForRangeStmt" and
            expr(forward["inner"][1]["inner"][0]["inner"][-1]) == "inputs" and
            expr(var(alias, "g")) == "input.grant" and "&" in alias["inner"][0]["type"]["qualType"] and
            "&" in forward["inner"][-2]["inner"][0]["type"]["qualType"] and
            expr(guard_["inner"][0]) == ("!", ("input.annotation.operator bool",)) and
            expr(keep) == ("=", "floor", "g.last"), "advance through actual input list")
    a, left, b, right = guard_["inner"][1]["inner"]
    checked(expr(a) == ("=", "g.first", ("qMax", "floor", "g.first")) and
            expr(b) == ("=", "g.last", ("qMax", "g.first", "g.last")), "monotone cuts")
    for loop, field, direction in ((left, "g.first", "++"), (right, "g.last", "--")):
        checked(loop["kind"] == "WhileStmt" and tuple(map(expr, loop["inner"])) ==
                (("!", ("boundary", "source", field)), (direction, field)), "inward alignment")
    return """From Corelib Require Import Lists.ListDef.
Require Import EditRender Native MiddleProgram WriteState GapProgram.
(* Negative observations are None. A negative proposed bound is mapped
   to zero here, exactly the lower clamp in the reverse pass. *)
Definition startOf (x:option nat):=match x with Some a=>a|None=>0 end.
Definition afterOf (x:option nat):=match x with Some a=>S a|None=>0 end.
Definition recover left right first last (missing rebase:bool) :=
 let atNext:=startOf right in
 let beginAt:=if orb rebase missing then
   match first with Some f=>f | None=>if missing then atNext else afterOf left end
   else afterOf left in
 let selectedEnd:=match last with Some z=>S z|None=>beginAt end in
 let endAt:=match right with Some r=>if rebase then selectedEnd else r
                          | None=>selectedEnd end in
 match first with
 | None=>if missing then (atNext,atNext) else (beginAt,endAt)
 | Some _=>(beginAt,endAt)
 end.
Inductive Pending :=
 | Fixed (a z:nat) (wire:Text) (obs:Live)
 | Visible (a z:nat) (spell:nat->nat->Text) (obs:Live) (pinned:bool).
Fixpoint upper (xs:list Pending) endAt : nat*list Pending :=
 match xs with
 | []=>(endAt,[])
 | h::t=>let '(cap,ts):=upper t endAt in
   match h with
   | Fixed a z w obs=>(a,h::ts)
   | Visible a z f obs pinned=>
       let first:=Nat.min a cap in
       ((if pinned then first else cap),Visible first (Nat.min z cap) f obs pinned::ts)
   end
 end.
Definition inward source step pos :=
 scan (fun i=>negb (seam source i)) step (length source) pos.
Fixpoint bindLeft source floor xs : list Input :=
 match xs with
 | []=>[]
 | Fixed a z w obs::rest=>input a z (Some w) [] obs::bindLeft source z rest
 | Visible l r f obs _::rest=>
    let a:=inward source S (Nat.max floor l) in
    let z:=inward source Nat.pred (Nat.max a r) in
    input a z None (f a z) obs::bindLeft source z rest
 end.
Definition bindRecovery source xs := bindLeft source 0 (snd (upper xs (length source))).

(* Ordered retained runs, annotations and table/escape token boundaries
   are observations. Both gaps and the final position are computed. *)
Require Origins NoteProgram LocationLoop Kernel.
Definition retained:=(Origins.Retained*option NoteProgram.Note)%type.
Record Delta:=delta { oldFirst:nat; oldLimit:nat; newFirst:nat; newLimit:nat }.
Inductive InputSite := Region (d:Delta) | Annotation (note:NoteProgram.Note).
Definition issue x z y q more:=
 if andb (Nat.eqb x z) (Nat.eqb y q) then more else Region (delta x z y q)::more.
Definition annotate len (note:option NoteProgram.Note) more :=
 match note with Some m=>if Nat.leb (NoteProgram.past m) len then Annotation m::more else more
              | None=>more end.
Fixpoint sites len n m x y (runs:list retained):option (list InputSite):=
 match runs with
 | []=>Some (issue x n y m [])
 | (r,note)::t=>
   let a:=Origins.original r in let b:=Origins.destination r in let k:=Origins.width r in
   if andb (Kernel.permits x n a k) (Kernel.permits y m b k) then
    match sites len n m (a+k) (b+k) t with
    | Some rest=>Some (issue x a y b (annotate len note rest))
    | None=>None end
   else None
 end.
Definition Map:=nat->option LocationLoop.Token.
Record Edges:=edges { preceding:option nat; next:option nat; beginAt:option nat;
                      final:option nat; missingLeft:bool }.
Definition bounds len n (column:Map) d :=
 let x:=oldFirst d in let z:=oldLimit d in
 let prior:=match x with 0=>None|S j=>option_map LocationLoop.last (column j) end in
 let following:=if Nat.ltb z n then option_map LocationLoop.first (column z) else Some len in
 let low:=if Nat.ltb x n then option_map LocationLoop.first (column x) else None in
 let high:=if Nat.ltb x z then option_map LocationLoop.last (column (z-1)) else None in
 edges prior following low high
   (match x,prior with S _,None=>true | _,_=>false end).
"""
