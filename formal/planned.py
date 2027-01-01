"""Bind the pre-render request, persistent root and immutable history receipt."""
if __package__:
    from .frames import methods, init, expect, returned, early
    from .viewport import checked, expr, strip
else:
    from frames import methods, init, expect, returned, early
    from viewport import checked, expr, strip


def plan(m):
    reject, a, b, capacity, result = m["prepare"]
    invalid = ("defaultValue","std::optional<PlannedInput>")
    signs = early(reject,invalid)
    negative = lambda n: ("<",n,"0")
    checked(signs==("||",("||",("||",negative("size"),negative("anchor")),
                         negative("focus")),negative("units")), "all four signed inputs")
    def bound(stmt,name):
        op, typ, call = expr(init(stmt,name))
        checked((op,typ)==("construct","int") and call[1:]==("anchor","focus")
                and call[0] in ("lowerEdge","upperEdge"),"signed selection")
        return call[0]
    low = bound(a,"first")
    high = bound(b,"last")
    checked(early(capacity,invalid)==("!",("spliceable","size","first",("-","last","first"),
            "units",("-",("max",),"1"))),"input size including native terminal")
    returned(result,("rect","size",("fields","first",("-","last","first"),"first",
                                    ("construct","int","units"))))
    normalize, window, accepted = m["acknowledges"]
    checked(early(normalize,False)==("!",("editableExtent","this.size","extent","pos","removed","added")),
            "native bounds before range narrowing")
    expect(init(window,"window"),("fields","this.delta.before",("+","this.delta.before","this.delta.removed")))
    test = ("restrictChange","window","pos","removed","added")
    for reported, issued in [("pos","before"),("removed","removed"),("added","added")]:
        test = ("&&",test,("==",reported,"this.delta."+issued))
    returned(accepted,test)
    return f"""From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Native NativeEdit Notice.
Record Receipt := receipt {{ position:nat; removed:nat; added:nat }}.
Definition prepare limit (s:Text) a b (v:Text) :=
  let first:={low} a b in let stop:={high} a b in
  if spliceable (length s) first (stop-first) (length v) limit
  then Some (receipt first (stop-first) (length v),
             splice s first (stop-first) v)
  else None.
Definition acknowledge limit n m r p k j :=
  match nativeExtent (Some n) (Some m) (Some p) (Some k) (Some j) with
  | None=>false
  | Some (take,put)=>
    match nativeRestrict limit (Some (position r)) (Some (position r+removed r))
           (Some p) (Some take) (Some put) with
    | None=>false
    | Some (where_,used,made,_)=>andb (andb (Nat.eqb where_ (position r))
              (Nat.eqb used (removed r))) (Nat.eqb made (added r))
    end
  end.
"""


def projection(edit, history):
    issued, delta, bad, root, apply, reject, publish, done = edit
    expect(init(issued,"issued"),"document")
    expect(init(delta,"delta"),("plan.change",))
    checked(early(bad,False)==("||",("!=",("plan.before",),("base.runs.covered",)),
            ("!=",("value.size",),"delta.added")),"issued lengths")
    expect(init(root,"next"),"base.runs")
    expect(apply,("next.replace","delta.before","delta.removed",("move","value")))
    checked(early(reject,False)==("||",("!",("encode","next")),("!",("issued.current",True))),
            "check owner after encoding")
    expect(publish,("project",("move","next")))
    returned(done,True)
    bind, scope, paint, result = history["projectInput"]
    expect(init(bind,"active"),("fields",("&","target"),"plan",("fields","this.inputEpoch",
           "target.runs",("plan.change",),("defaultValue","std::optional<InputBasis>"),("defaultValue","QList<TextDiff::Change>")),
           ("move","candidate"),"fieldDefault"))
    slot, reference = init(scope,"dispatch")["inner"]
    expect(slot,"this.issuedInput")
    expect(reference,("&","active"))
    expect(paint,("operator()","paint"))
    returned(result,"active.accepted")
    consume,_,_,_,_,_,_,record,adoption,_,_,_=history["recordInput"]
    expect(init(consume,"delivery"),("exchange","this.issuedInput","nullptr"))
    gate, accept = adoption["inner"]
    count = ((("operator->","this.doc"),"characterCount"),)
    expect(gate,("&&",("&&",("&&",("&&",("&&",("&&",("&&","delivery",("receipt.operator bool",)),"authored"),("extra.isEmpty",)),
           ("==","delivery.destination",("&","base"))),("operator==",("delivery.prior.epoch.lock",),"this.inputEpoch")),
           ("delivery.plan.acknowledges",("-",count,"1"),"pos","removed","added")),
           ("delivery.matches","runs","base.runs",("operator*","receipt"))))
    write, restore, flag, send = accept["inner"]
    expect(write,("operator=","base.runs",("move","delivery.candidate")))
    expect(restore,("operator=","this.beforeInput",("move","delivery.prior")))
    expect(flag,("=","delivery.accepted",True))
    returned(send,("operator*","receipt"))
    dispatch, ordinary = history["applyText"]
    checked(early(dispatch,None)==("&&",("&&",("this.acceptsInput",),("this.authorText.operator bool",)),
            ("operator()","this.authorText","target","value","paint")),"one projection dispatch")
    expect(ordinary,("operator()","paint"))


def extract_planned():
    src="document/edit.h"
    m=methods(src,"SourceEdit::PlannedInput",{"prepare":4,"acknowledges":4})
    projection(methods(src,"SourceEdit::Edit",{"applyText":7})["applyText"],
               methods("editor/undohistory.h","UndoHistory",{"recordInput":5,"applyText":3,"projectInput":4}))
    return plan(m)+editor_gate(methods("editor/editor.h","Editor",{"authorText":3})["authorText"])

def editor_gate(body):
    # Observations have different names at different call sites. A
    # cursor that was live on entry can have become null on the next read.
    if __package__:
        from .viewport import lower
    else:
        from viewport import lower
    raw, mode, base, row, local, coverage, value, normalize, choose, stop, delta, _, encode, dispatch = body
    expect(init(raw,"raw"), ("this.inSource",))
    selected = ("if","raw",("this.source.document",),("this.page.document",))
    locked = lower(early(mode,False), {
        "this.loading":"loading", ("this.isReadOnly",):"locked", ("cursor.isNull",):"gone",
        ("cursor.hasComplexSelection",):"complex",
        ("!=",("cursor.document",),selected):"(negb attached)"})
    expect(init(base,"base"), ("if","raw","this.sourceEdits","this.bodyBaseline.visible"))
    expect(init(row,"row"), ((("cursor.document",),"findBlock"),("cursor.selectionStart",)))
    restricted = lower(early(local,False), {
        "raw":"raw", ("this.bodyBasis.operator bool",):"basis",
        ("sameSnapshot",((("operator->","this.bodyBasis"),"text"),),"this.markdown"):"current",
        "this.page.linkPage":"link","this.projectedDraft":"projected",
        ("this.pendingSection.operator bool",):"pending", ("verbatim","row"):"verbatim",
        ("cursor.currentTable",):"table",
        (">=",("cursor.selectionEnd",),("+",("row.position",),("row.length",))):"(negb within)"})
    ready = lower(early(coverage,False),{
        ("cursor.isNull",):"lost", ("row.isValid",):"valid",
        ("!=",("base.runs.covered",),("-",((("cursor.document",),"characterCount"),),"1")):
        "(negb (Nat.eqb available displayed))"})
    expect(init(value,"value"), ("normalized","text"))
    expect(normalize, ("value.replace","ParagraphSeparator","10","default"))
    expect(init(choose,"plan"), ("prepare",("base.runs.covered",),("cursor.anchor",),
                                  ("cursor.position",),("value.size",)))
    checked(early(stop,False)==("||",("!",("plan.operator bool",)),
           ("&&",("!",("cursor.hasSelection",)),("value.isEmpty",))),"an empty insertion is not a command")
    expect(init(delta,"change"), ((("operator->","plan"),"change"),))
    first = init(encode,"encode")["inner"][-1]["inner"][0]
    checked(early(first,True)=="raw","source pane already owns the raw spelling")
    fn, host, doc, root, plan_, text, transform, callback = strip(dispatch["inner"][0])["inner"]
    checked("Host" in host["type"]["qualType"], "only the editing host can issue a draft")
    checked(tuple(map(expr,(fn,doc,root,plan_,text,transform)))==
            ("applyText","this.committed","base",("operator*","plan"),("move","value"),"encode"),
            "the same input and plan must reach Edit")
    destination, accept = strip(callback)["inner"][-1]["inner"]
    expect(init(destination,"history"),("if","raw","this.sourceHistory","this.page.history"))
    gate,notify=accept["inner"]
    expect(gate,("&&",("history.projectInput","base",("move","candidate"),("operator*","plan"),"paint"),
                 ("||",("operator[]","closers.widest","0"),("operator[]","closers.widest","1"))))
    expect(notify,("this.noteFenceDependency","row","closers"))
    return f"""Definition entryGate (raw loading locked gone complex attached basis current
    link projected pending verbatim table within lost valid:bool) (available displayed:nat) :=
  if {locked} then false else if {restricted} then false else negb {ready}.
"""
