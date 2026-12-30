"""Extract the complete-erasure decision and the two different Qt styles.

Block char format and input char format are separate writes. A late change
of the current selection cannot pick the input style after removal.
"""
if __package__:
    from .frames import methods, init, expect, early, returned, arrow
    from .viewport import checked, expr, lower, strip
else:
    from frames import methods, init, expect, early, returned, arrow
    from viewport import checked, expr, lower, strip


def ingress(m):
    blocked, first, answer = m["clearsOwner"]
    checked(early(blocked,False)==("||",("range.isNull",),("!",("range.hasSelection",))),"empty selection")
    expect(init(first,"row"),((("range.document",),"findBlock"),("range.selectionStart",)))
    returned(answer, ("clearsOwner",("range.selectionStart",),("range.selectionEnd",),
            ("-",((("range.document",),"characterCount"),),"1"),("row.position",),
            ("-",("+",("row.position",),("row.length",)),"1"),
            ("sourceLine","row"),("range.hasComplexSelection",)))
    # Both modifier families use the same selection before trying any
    # specialised deletion. Structural breaks take priority over either selection.
    keys, erase = m["keyPressEvent"][12]["inner"]
    expect(keys,("&&",("||",("operator==","lineMods","NoModifier"),
           ("operator==","lineMods","ControlModifier")),("||",("==",("event.key",),"Key_Backspace"),
           ("==",("event.key",),"Key_Delete"))))
    cursor, back, word, boundary, select, classify, special, ordinary = erase["inner"]
    expect(boundary["inner"][0],("this.eraseBlankBoundary","c","back"))
    handled,done=boundary["inner"][1]["inner"]
    expect(handled,("event.accept",))
    returned(done,None)
    expect(init(cursor,"c"),("this.textCursor",))
    expect(init(back,"back"),("==",("event.key",),"Key_Backspace"))
    expect(init(word,"word"),("operator==","lineMods","ControlModifier"))
    check, move = select["inner"]
    expect(check,("&&",("!",("c.hasSelection",)),("!",("code",("c.block",)))))
    unit, action = move["inner"]
    expect(init(unit,"unit"),("if","word",("if","back","PreviousWord","NextWord"),
           ("if","back","PreviousCharacter","NextCharacter")))
    expect(action,("c.movePosition","unit","KeepAnchor","default"))
    expect(init(classify,"release"),("clearsOwner","c"))
    checked(expr(special["inner"][0])[:2]==("&&",("&&",("!","release"),
            ((("this.textCursor",),"hasSelection"),))),"whole deletion takes precedence")
    cond, call = ordinary["inner"]
    checked(expr(cond)[1][:2]==("||","release"),"same scope for keyboard and word deletion")
    expect(call["inner"][0], ("this.eraseText","c"))
    condition, call = m["cut"][-1]["inner"]
    checked(expr(condition)[:2]==("||",("clearsOwner","c")),"cut shares erasure precedence")
    expect(call,("this.eraseText","c"))
    checked(early(m["insertPlainText"][1],("this.eraseText","range"))==
            ("&&",("&&",("text.isEmpty",),("!",("this.isReadOnly",))),
             ("||",("clearsOwner","range"),("this.automaticDeletion","range"))),
            "programmatic deletion")
    test, body = m["inputMethodEvent"][13]["inner"]
    expect(test,("&&",("&&",("&&","committing",((("event.commitString",),"isEmpty"),)),
           ((("event.preeditString",),"isEmpty"),)),("!",(arrow("plan","separate"),))))
    c,a,z,act = body["inner"]
    expect(init(c,"range"),"logical")
    expect(a,("range.setPosition",(arrow("plan","firstCut"),),"default"))
    expect(z,("range.setPosition",(arrow("plan","endCut"),),"KeepAnchor"))
    expect(act["inner"][0], ("clearsOwner","range"))
    expect(act["inner"][1]["inner"][0],("this.eraseText","range"))


def program(m):
    ingress(m)
    locked, bind, original, endpoints, release, style, fallback, begin, clean, refresh, close, undo, use, publish, _, _ = m["eraseText"]
    reject = lower(early(locked,None),{("this.isReadOnly",):"locked",("c.isNull",):"gone",
        ("!=",("c.document",),("this.document",)):"(negb attached)",
        ("c.hasSelection",):"selected"})
    expect(init(bind,"intent"),("this.inputRange.bind","c",("!","this.automaticReading")))
    expect(refresh["inner"][0],("&&",("&&","this.automaticReading",("!","release")),
                               ("!",("c.hasSelection",))))
    expect(refresh["inner"][1],("annotate","c",("readingLanguage",),"Typed",("readingCategories",)))
    expect(init(original,"original"),("this.textCursor",))
    checked([(v["name"],expr(v["inner"][0])) for v in endpoints["inner"]]==
            [("anchor",("original.anchor",)),("position",("original.position",))],"directed cursor")
    expect(init(release,"release"),("clearsOwner","c"))
    expect(init(style,"input"),("this.replacementFormat","c"))
    condition, form = fallback["inner"]
    replace = lower(expr(condition),{"release":"release",("input.operator bool",):"found"})
    first, props, apply = form["inner"]
    expect(init(first,"first"),((("this.document",),"findBlock"),("c.selectionStart",)))
    expect(init(props,"format"),("first.blockFormat",))
    expect(apply,("operator=","input",("if",("format.hasProperty","ProseFont"),
            ("proseFont",("storedProseFont","format"),"first"),("rect",))))
    expect(begin,("this.beginReplacement","c","default"))
    guard, reset = clean["inner"]
    empty = lower(expr(guard),{"release":"release",
                  ("==",((("c.block",),"length"),),"1"):"(Nat.eqb remaining 0)"})
    block, character = reset["inner"]
    paragraph = lower(expr(block["inner"][0]),{("verbatim",("c.block",)):"verbatim",
                      ("horizontalRule",("c.block",)):"rule"})
    standard, preserve, submit = block["inner"][1]["inner"]
    expect(init(standard,"plain"),("standardParagraphFormat",("this.document",)))
    exists, copy = preserve["inner"]
    expect(exists,("!",((("this.document",),"isEmpty"),)))
    expect(copy,("copySeparator","plain",("c.blockFormat",)))
    expect(submit,("c.setBlockFormat","plain"))
    valid = lower(expr(character["inner"][0]),{("c.currentTable",):"table",
                  ("==",((("c.blockCharFormat",),"objectType"),),"NoObject"):"plainMarker"})
    expect(character["inner"][1], ("c.setBlockCharFormat",("operator*","input")))
    expect(close,("c.endEditBlock",))
    expect(undo,("this.history.setUndoSelection","anchor","position","default"))
    update = lower(expr(use["inner"][0]),{("input.operator bool",):"resolved",
                   ("c.hasSelection",):"stillSelected"})
    expect(use["inner"][1],("c.setCharFormat",("operator*","input")))
    expect(publish,("this.setTextCursor","c"))
    return f"""From Corelib Require Import Lists.ListDef.
Require Import EditRender.
Definition eraseReady (locked gone attached selected:bool):= negb {reject}.
Definition recover (release found:bool):={replace}.
Definition resetMarker (release:bool) remaining:={empty}.
Definition restoreBlock (verbatim rule:bool):={paragraph}.
Definition allowMarker (table plainMarker:bool):={valid}.
Definition setInput (resolved stillSelected:bool):={update}.
"""


def extract_erasure():
    if __package__:
        from .pieces import definition
    else:
        from pieces import definition
    native = {k: definition("OriginRuns::"+k) for k in ("Tree::lower","leaf","splice","clip","join")}
    baseline = methods("document/sourceedit.h","SourceEdit::Baseline",{"apply":5})["apply"]
    return program(methods("editor/writingpage.h","WritingPage", {
        "clearsOwner":1,"eraseText":1,"cut":0,"insertPlainText":1,
        "keyPressEvent":1,"inputMethodEvent":1}))+root_program(native,baseline)

def root_program(m, baseline):
    # A physical row or a child page has positive extent. In a complete
    # input root its exclusive end is the cumulative extent after shifts.
    start, pinned, storage, loop, done = m["Tree::lower"]
    checked([(x["name"],expr(x["inner"][0])) for x in start["inner"]] ==
            [("a","0"),("b",("this.count",))],"native lower bounds")
    cold = arrow("this.node","cold")
    expect(init(pinned,"pinned"),("if",((cold,"operator bool"),),
           (arrow(cold,"read"),),("rect",)))
    expect(init(storage,"rows"),("if",((cold,"operator bool"),),"pinned",arrow("this.node","entries")))
    test, scan = loop["inner"]
    expect(test,("<","a","b"))
    mid, past, fork = scan["inner"]
    expect(init(mid,"i"),("+","a",("/",("-","b","a"),"2")))
    child = ((arrow("this.node","children"),"at"),"i")
    expect(init(past,"past"),("if",arrow("this.node","height"),((child,"end"),),((("rows.at","i"),"end"),)))
    cmp, advance, shrink = fork["inner"]
    relation = lower(expr(cmp),{("<=",("+","past","this.shift"),"pos"):"(Nat.leb past pos)"})
    expect(advance,("=","a",("+","i","1")))
    expect(shrink,("=","b","i"))
    returned(done,"a")
    # Empty replacement [0,covered). Inspect the leaf front and back
    # loops and both terminal clips, including the early-exit order.
    guard, boundaries, small, select, read, descend, left, right, shift, mid, merge, final=m["splice"]
    checked(early(guard,"t")==("||",("&&",("!","removed"),("!","added")),
            ("&&",("!",("t.node.operator bool",)),("buffer.isEmpty",))),"empty root")
    expect(boundaries["inner"][0]["inner"][0],("+","pos","removed"))
    expect(small["inner"][0], ("||",("!",("t.node.operator bool",)),("!",arrow("t.node","height"))))
    items,count,reserve,cut,front,clip,insert,back,single,_=small["inner"][1]["inner"]
    expect(init(items,"items"),("defaultValue","QVector<Piece>"))
    expect(init(count,"count"),("if",("t.node.operator bool",),("t.count",),"0"))
    expect(reserve,("items.reserve",("+","count","2")))
    expect(init(cut,"first"),("if","count",("t.lower","pos"),"0"))
    for method,initial,limit in [(front,"0","first"),(back,("if","count",("t.lower","end"),"0"),"count")]:
        begin, _, test, inc, _=method["inner"]
        expect(init(begin,"n"),initial)
        expect(test,("<","n",limit))
        expect(inc,("++","n"))
    inside, prefix = clip["inner"]
    expect(inside,("<","first","count"))
    a, test = prefix["inner"]
    expect(init(a,"a"),("t.piece","first"))
    expect(test["inner"][0],("<","a.start","pos"))
    expect(insert["inner"][0],("!",("buffer.isEmpty",)))
    checked(early(single,("leaf",("move","items")))==("<=",("items.size",),"fanout"),"leaf result")
    absent = ("fields",("defaultValue","std::shared_ptr<const Page>"),"fieldDefault")
    checked(early(m["leaf"][0],absent)==("entries.isEmpty",),"empty leaf")
    expect(init(select,"i"),("qMin",("t.lower","pos"),("-",("t.count",),"1")))
    expect(init(read,"child"),("t.child","i"))
    expect(descend["inner"][0],("||",("&&","added",("||",("==","i",("-",("t.count",),"1")),
          ("<=","end",("child.end",)))),("&&",("&&",("!","added"),(">","pos",("child.first",))),
          ("<","end",("child.end",)))))
    expect(init(left,"left"),("clip","t","pos",True))
    expect(init(right,"right"),("clip","t","end",False))
    expect(shift["inner"][0],("right.node.operator bool",))
    expect(init(mid,"middle"),("defaultValue","Tree"))
    expect(merge["inner"][0],("!",("buffer.isEmpty",)))
    expect(merge["inner"][2]["inner"][0],("&&",("&&",("!","added"),
           ("left.node.operator bool",)),("right.node.operator bool",)))
    empty=("construct","Tree",absent)
    checked(early(m["clip"][1],("if","prefix",empty,"t"))==("<=","pos",("t.first",)) and
            early(m["clip"][2],("if","prefix","t",empty))==(">=","pos",("t.end",)),"outer seams")
    returned(final,("join",("join","left","middle"),"right"))
    checked(early(m["join"][0],"b")==("!",("a.node.operator bool",)),"empty child")
    # Baseline::apply observes unchanged view spelling before its empty
    # output branch. In particular an already empty pane is not a grant.
    for branch,condition,output in [(baseline[0],("operator==","output","this.exported"),"source"),
                                    (baseline[1],("output.isEmpty",),("rect",))]:
        if_, result = branch["inner"]
        expect(if_,condition)
        body, = result["inner"]
        checked(tuple(map(expr,strip(body)["inner"]))==(output,True),"empty projection")
    return f"""Require Import Metadata.
Definition pastAt (past pos:nat) := {relation}.
Fixpoint extent (xs:list nat) :=
  match xs with []=>0 | x::xs=>S x+extent xs end.
Definition lowerPage xs pos :=
  partition (fun i=>pastAt (extent (firstn (S i) xs)) pos) (S (length xs)) 0 (length xs).
Definition clearLeaf xs :=
  match lowerPage xs 0,lowerPage xs (extent xs) with
  | Some first,Some stop=>
    if andb (Nat.eqb first 0) (Nat.eqb stop (length xs)) then Some ([]:list nat)
    else None
  | _,_=>None
  end.
Definition outerClip (prefix:bool) xs pos :=
  if Nat.leb pos 0 then Some (if prefix then [] else xs)
  else if Nat.leb (extent xs) pos then Some (if prefix then xs else [])
  else None.
Definition clearRoot (branch:bool) xs :=
  match xs with
  | []=>Some []
  | _::_=>if branch then
      match outerClip true xs 0,outerClip false xs (extent xs) with
      | Some l,Some r=>Some (l++r)
      | _,_=>None end
    else clearLeaf xs
  end.
Definition emptyProjection (old exported:Text) :=
  match exported with []=>old | _::_=>[] end.
"""
