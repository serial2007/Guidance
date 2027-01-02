"""Project signed IME coordinates and the two-cut receipt.

The arithmetic domain for Qt counts is [0, INT_MAX-1]. Compute relative
coordinates in int64 before casting. A negative length has no unsigned
counterpart. Negative offsets are ordinary displacements, including INT_MIN.
"""
if __package__:
    from .frames import methods, init, expect, early, returned, arrow
    from .viewport import editor_declaration, expr, unique, checked, strip, ROOT, walk
else:
    from frames import methods, init, expect, early, returned, arrow
    from viewport import editor_declaration, expr, unique, checked, strip, ROOT, walk


def observe_plan():
    source = "document/inputmethod.h"
    record = editor_declaration("../"+source, "InputMethod::Plan", "CXXRecordDecl", "Plan")
    constructor = unique(n for n in record["inner"] if n.get("kind")=="CXXConstructorDecl"
                         and not n.get("isImplicit") and len(n.get("inner",()))>4)
    checked([(item["anyInit"]["name"], expr(unique(item["inner"]))) for item in constructor["inner"]
             if item["kind"]=="CXXCtorInitializer"]==[("origin","a"),("selected","n"),("at","p"),
                                                       ("length","k")], "input plan fields")
    m = methods(source, "InputMethod::Plan", {"resolve":7,"start":0,"deleted":0,"target":0,
                                             "erased":0,"firstCut":0,"endCut":0,"separate":0})
    bad, lo, hi, cap, left, adj, valid, room, result = m["resolve"]
    none = ("defaultValue","std::optional<Plan>")
    nonnegative = ("||", ("<","size","0"), (">","size","limit"))
    for key in ("anchor","focus","removed","put","preedit"):
        nonnegative = ("||", nonnegative, ("<",key,"0"))
    checked(early(bad,none)==nonnegative, "IME signed arguments")
    expect(init(lo,"first"), ("construct","int",("lowerEdge","anchor","focus")))
    expect(init(hi,"last"), ("construct","int",("upperEdge","anchor","focus")))
    checked(early(cap,none)==(">","last","size"), "selection capacity")
    expect(init(left,"rest"), ("-","size",("-","last","first")))
    expect(init(adj,"point"), ("+",("construct","std::int64_t","first"),"offset"))
    checked(early(valid,none)==("||",("<","point","0"),
            ("!",("spliceable","rest","point","removed","put","limit"))), "post-selection validity")
    checked(early(room,none)==(">","preedit",("-","limit",("+",("-","rest","removed"),"put"))),
            "preedit capacity")
    returned(result, ("rect","first",("-","last","first"),("construct","int","point"),"removed"))
    fields = {"this.origin":"start", "this.selected":"deleted", "this.at":"target", "this.length":"erased"}
    for field, name in fields.items():
        returned(unique(m[name]), field)

    def lower(term):
        if term in fields:
            return "("+fields[term]+" p)"
        if term=="0":
            return "0"
        op, *args = term
        if op=="construct" and args[0]=="int":
            return lower(args[1])
        if op=="if":
            return "(if {} then {} else {})".format(*map(lower,args))
        x, y = map(lower,args)
        if op=="!=":
            return f"(negb (Nat.eqb {x} {y}))"
        decision = {"==":"Nat.eqb","&&":"andb","||":"orb","<":"Nat.ltb","+":"Nat.add",
                    "lowerEdge":"lowerEdge","upperEdge":"upperEdge"}[op]
        return f"({decision} {x} {y})"

    code = """Require Import Kernel EditRender StringEditor.
Record Plan := plan { start:nat; deleted:nat; target:nat; erased:nat }.
Definition shiftPoint base delta :=
  match delta with
  | Negative n => if Nat.leb n base then Some (base-n) else None
  | Offset n => Some (base+n)
  end.
Definition resolve limit size selection delta removed put preedit :=
  match anchor selection,focus selection,removed with
  | Offset a,Offset b,Offset k =>
    let s:=lowerEdge a b in let z:=upperEdge a b in
    if Nat.ltb size z then None else
    let rest:=size-(z-s) in
    match shiftPoint s delta with
    | None=>None
    | Some p=>
      if spliceable rest p k put limit then
        if Nat.leb preedit (limit-(rest-k+put)) then Some (plan s (z-s) p k)
        else None
      else None
    end
  | _,_,_=>None end.
"""
    for name in ("firstCut","endCut","separate"):
        term = unique(m[name])
        checked(term["kind"]=="ReturnStmt",name)
        code += f"Definition {name} p := {lower(expr(unique(term['inner'])))}.\n"
    return code


def receipt():
    source = "document/edit.h"
    m=methods(source,"SourceEdit::InputRange",{"bindCommit":2,"recordNotification":8,"record":5})
    observed = (ROOT/"src"/source).read_bytes()

    def invocation(call, name, args):
        # In a function template Clang has not resolved capture's return
        # type. Validate both the referenced member and its ordered AST operands.
        target, *values = strip(call)["inner"]
        a,z = target["range"]["begin"],target["range"]["end"]
        checked(target["kind"]=="UnresolvedMemberExpr" and
                observed[a["offset"]:z["offset"]+z["tokLen"]].decode()==name and
                tuple(map(expr,values))==args, "receipt call "+name)

    prev, bind, _ = m["bindCommit"]
    expect(init(prev,"previous"),"this.active")
    guard, set_ = bind["inner"]
    expect(guard,"enabled")
    extent, special = set_["inner"]
    expect(extent,("operator=","this.active",("construct","Intent",
           ("fields",("fields",("plan.firstCut",),("plan.endCut",)),("defaultValue","std::optional<InputMethod::Plan>")))))
    cond, apply = special["inner"]
    expect(cond, ("plan.separate",))
    expect(apply, ("operator=",arrow("this.active","split"),"plan"))
    none = ("defaultValue","std::optional<TextDiff::Change>")
    gate,probe,draft,issue,observe,action,splitReceipt,publish,advance,done=m["recordNotification"]
    checked(early(gate,none)==("!",("editableExtent",("origins.runs.covered",),"after","pos","removed","added")),
            "native marker clipping")
    expect(init(probe,"probe"),("*","this"))
    expect(init(draft,"draft"),"origins")
    invocation(init(issue,"receipt"),"probe.record",("draft","pos","removed","added","capture"))
    missing,other,retained=action["inner"]
    expect(missing,("!","receipt"))
    equal,extras,independent=unique(other["inner"])["inner"]
    expect(equal,("==","removed","added"))
    bad,pop=extras["inner"]
    checked(early(bad,none)==("||",("!",("observe","pos","pos","removed")),("extra.isEmpty",)),
            "a disjoint display-only notice is not an edit")
    expect(pop,("=","receipt",("extra.takeFirst",)))
    fresh,read,reject=independent["inner"]
    expect(init(fresh,"independent"),("defaultValue","InputRange"))
    invocation(read["inner"][1],"independent.record",("draft","pos","removed","added","capture"))
    checked(early(reject,none)==("!","receipt"),"separate transaction")
    expect(retained["inner"][0],("&&","this.active",("!",("retained",("operator*","receipt"),
           "pos","removed","added",arrow("this.active","split"),"observe"))))
    clear,exit_=retained["inner"][1]["inner"]
    expect(clear,("extra.clear",))
    returned(exit_,none)
    consumed,sequence=splitReceipt["inner"]
    flag=lambda n:((arrow(n,"split"),"operator bool"),)
    expect(consumed,("&&",("&&",("&&",("this.active.operator bool",),flag("this.active")),
                         ("probe.active.operator bool",)),("!",flag("probe.active"))))
    owner,rest,written,seam,second,first=sequence["inner"]
    expect(init(owner,"plan"),("operator*",arrow("this.active","split")))
    a,d,t,k=((f"plan.{n}",) for n in ("start","deleted","target","erased"))
    expect(init(rest,"kept"),("operator-",("operator-","receipt.removed",d),k))
    expect(init(written,"written"),("operator-","receipt.added","kept"))
    expect(init(seam,"seam"),("if",("<",a,t),a,("+",("-",a,k),"written")))
    expect(second,("extra.prepend",("fields",t,k,t,"written")))
    expect(first,("=","receipt",("construct","TextDiff::Change",("fields",a,d,"seam","0"))))
    expect(publish,("operator=","origins.runs",("move","draft.runs")))
    expect(advance,("operator=","this.active","probe.active"))
    returned(done,"receipt")
    old, next_, clip, cap, branch, store, done=m["record"]
    expect(init(old,"before"),("origins.runs.covered",))
    expect(init(next_,"next"),"this.active")
    checked(early(clip,none)==("&&",("next.operator bool",),("!",("restrictChange",arrow("next","extent"),
            "pos","removed","added"))), "bound notification")
    checked(early(cap,none)==("!",("spliceable","before","pos","removed","added",("-",("max",),"1"))),
            "guard receipt")
    test, split, linear=branch["inner"]
    expect(test,("&&",("next.operator bool",),((arrow("next","split"),"operator bool"),)))
    plan, check, gap, length, capture, enough, local, erase, replace, publish, reset=split["inner"]
    expect(init(plan,"plan"),("operator*",arrow("next","split")))
    checked(early(check,none)==("||",("!=","pos",("plan.firstCut",)),("!=","removed",("-",("plan.endCut",),"pos"))),
            "joined change extent")
    expect(init(gap,"kept"),("-",("-","removed",("plan.deleted",)),("plan.erased",)))
    checked(early(length,none)==("||",("<","kept","0"),(">","kept","added")), "kept middle")
    expect(init(capture,"value"),("capture",("plan.target",),("-","added","kept")))
    checked(early(enough,none)==("!=",("value.size",),("-","added","kept")),"complete IME receipt")
    expect(init(local,"runs"),"origins.runs")
    expect(erase,("runs.replace",("plan.start",),("plan.deleted",),("rect",)))
    invocation(replace,"runs.replace",(("plan.target",),("plan.erased",),("move","value")))
    expect(publish,("operator=","origins.runs",("move","runs")))
    expect(reset,((arrow("next","split"),"reset"),))
    capture, enough, replace=linear["inner"]
    expect(init(capture,"value"),("capture","pos","added"))
    checked(early(enough,none)==("!=",("value.size",),"added"),"linear receipt")
    invocation(replace,"origins.runs.replace",("pos","removed",("move","value")))
    expect(store,("operator=","this.active","next"))
    returned(done,("construct","TextDiff::Change",("fields","pos","removed","pos","added")))


def extract_ime():
    receipt()
    composition()
    closure=delivery()
    return observe_plan()+closure+"""
Definition consumedSplit (active hadSplit remaining stillSplit:bool) :=
 andb (andb (andb active hadSplit) remaining) (negb stillSplit).
Definition splitReceipt p removed added :=
 let retained:=removed-deleted p-erased p in
 let written:=added-retained in
 let seam:=if Nat.ltb (start p) (target p) then start p else start p-erased p+written in
 ((start p,deleted p,seam,0),(target p,erased p,target p,written)).
"""

def trigger(editor):
    typed = editor["typeDelimiter"][3]["inner"][0]
    key = ("operator[]","text","0")
    expect(typed, ("&&", ("&&", ("&&", ("!", ("this.delimiter.operator bool",)),
             ("==", ("text.size",), "1")), ("typed", ((key,"unicode"),))),
             ("this.typePunctuation",key)))
    destination = ("if","math",("this.formulaPanel.input.inputCursor",),("this.page.inputCursor",))
    cursor, code, spacing, loop, whole = editor["inputRun"]
    expect(init(cursor,"cursor"),destination)
    expect(init(code,"code"), ("&&",("!","math"),("||",("code",("cursor.block",)),
          ((("this.page.inputFormat",),"fontFixedPitch"),))))
    expect(init(spacing,"inspectSpace"),("&&",("!","math"),("!","code")))
    begin, _, condition, step, body = loop["inner"]
    expect(init(begin,"i"),"0")
    expect(condition,("<","i",("text.size",)))
    expect(step,("++","i"))
    char, empty, eligible, eol, control, word, token = body["inner"]
    expect(init(char,"ch"),("operator[]","text","i"))
    expect(init(empty,"space"),False)
    when, inspect = eligible["inner"]
    expect(when,("&&","inspectSpace",("operator==","ch","32")))
    reset, prefix = inspect["inner"]
    expect(reset,("=","inspectSpace",False))
    checked(expr(prefix)[:2]==("=","space"),"candidate space cannot modify the scan cursor")
    same = lambda x: ("operator==","ch",x)
    expect(init(eol,"line"), ("||", ("||", ("||",same("13"),same("10")),
           same("LineSeparator")),same("ParagraphSeparator")))
    test, resume = control["inner"]
    expect(test, ("!", ("splitUnit", ("ch.unicode",), "math","code", ("typed",("ch.unicode",)),
                    "space","line")))
    checked(resume["kind"]=="ContinueStmt" and early(word,"i")=="i","consume full ordinary run")
    returned(token, ("if", ("&&", ("&&",same("13"), (">", ("text.size",), "1")),
                    ("operator==", ("operator[]","text","1"),"10")),"2","1"))
    returned(whole, ("text.size",))

    text, blank, math, focus, allowed, many, formula, default=editor["commitMarkup"]
    expect(init(text,"text"),("event.commitString",))
    checked(early(blank,False)==("text.isEmpty",),"empty IME commit")
    expect(init(math,"math"),("==","target","this.formulaPanel.input"))
    expect(init(focus,"cursor"),destination)
    checked(early(allowed,False)==("!", ("eligible",("cursor.hasSelection",),
            ("this.page.isReadOnly",),("!",((("event.preeditString",),"isEmpty"),)),
            ("||",("event.replacementLength",),("event.replacementStart",)),
            ("&&",("!","math"),("||",("this.page.textOnly",),("this.editingFormula",))))),
            "preedit or selection cannot enter conversion")
    check, runs = many["inner"]
    expect(check,(">",("text.size",),"1"))
    read, split = runs["inner"]
    expect(init(read,"n"),("this.inputRun","text","math"))
    more, branch = split["inner"]
    expect(more,("<","n",("text.size",)))
    lifetime, owner, indices, mode, loop, done = branch["inner"]
    expect(init(lifetime,"self"),"this")
    expect(init(owner,"document"),("this.page.document",))
    checked([(x["name"], expr(x["inner"][0])) for x in indices["inner"]] == [("at","0"),("length","n")],
            "start at the first undelivered unit")
    expect(init(mode,"formula"), "math")
    always, actions = loop["inner"]
    expect(always, True)
    event, payload, dispatch, advance, stop, observe, next_ = actions["inner"]
    expect(init(event,"part"),("defaultValue","QInputMethodEvent"))
    expect(payload,("part.setCommitString",("text.sliced","at","length"),"default","default"))
    send, view, arg = strip(dispatch)["inner"]
    expect(send,"sendEvent")
    choose, positive, negative = strip(view)["inner"]
    expect(choose,"formula")
    expect(unique(positive["inner"]),"this.formulaPanel.input")
    expect(negative,"this.page")
    expect(arg,("&","part"))
    expect(advance,("+=","at","length"))
    end, leave = stop["inner"]
    guard = ("==","at",("text.size",))
    for expired in (("!",("self.operator bool",)),("!",("document.operator bool",)),
            ("operator!=", ("this.page.document",),"document"),("this.inSource",),("this.isReadOnly",)):
        guard = ("||",guard,expired)
    expect(end,guard)
    checked(leave["kind"]=="BreakStmt","stop on stale destination")
    expect(observe,("=","formula",("this.editingFormula",)))
    expect(next_,("=","length",("this.inputRun",((("construct","QStringView","text"),"sliced"),"at"),"formula")))
    returned(done,True)
    returned(default,("this.typeDelimiter","text"))

def wiring(body, source):
    # The source and rich editors bind before Qt can coalesce layout
    # notifications. Explicit replacements use the same plan as typing.
    call = ("inputPlan", ("this.inputCursor",), ("*","event"))
    stop = ("!",("plan.operator bool",))
    ignore = ("event.ignore",)
    pending = ("!", ((("event.preeditString",),"isEmpty"),))
    eventText = ("!", ((("event.commitString",),"isEmpty"),))
    expect(init(source[0],"plan"),call)
    checked(early(source[1],ignore)==stop,"source guard")
    expect(init(source[2],"bind"),("||", eventText, (arrow("plan","erased"),)))
    expect(init(source[3],"receipt"),("this.inputRange.bindCommit",("operator*","plan"),"bind"))
    checked(early(body[0],None)==("this.isReadOnly",),"locked body")
    expect(init(body[1],"logical"),("this.inputCursor",))
    expect(init(body[2],"plan"),("inputPlan","logical",("*","event")))
    checked(early(body[3],ignore)==stop,"body guard")
    expect(init(body[4],"replacement"),("this.textCursor",))
    expect(init(body[5],"committing"),("||",eventText,(">",("event.replacementLength",),"0")))
    def local(name):
        return init(unique(stmt for stmt in body if stmt.get("kind")=="DeclStmt" and
                           stmt["inner"][0].get("name")==name),name)
    expect(local("preview"),("this.compositionSelection.preview",("&&",("!","committing"),pending)))
    expect(local("step"),("this.compositionSelection.advance","replacement","committing",pending))
    expect(local("input"),("this.replacementFormat","logical"))
    expect(local("linear"),("&&",("&&","committing",("!","annotate")),("!",("logical.hasComplexSelection",))))
    lower, upper = (arrow("plan","firstCut"),), (arrow("plan","endCut"),)
    expect(local("insertion"),("this.history.expectTyping",("if",("&&",("this.surface.windowed",),"linear"),
           lower,("-","1")),("-",upper,lower)))
    expect(local("intent"),("this.inputRange.bindCommit",("operator*","plan"),"linear"))


def composition():
    m = methods("editor/inputmethod.h","EditorInput::Composition",{"logical":1,"advance":3,"active":1,"capture":1,"clear":0})
    returned(unique(m["active"]),("&&",("&&",("!",("this.held.isNull",)),("!",("cursor.isNull",))),
             ("activeSelection",("this.held.hasSelection",),
              ("==",("this.held.document",),("cursor.document",)),("!",("cursor.hasSelection",)),
              ("==",("cursor.position",),("this.held.selectionStart",)))))
    save,bind=m["capture"]
    expect(save,("operator=","this.held","cursor"))
    from_members=[x.get("name") for x in walk(bind) if x.get("kind")=="MemberExpr"]
    checked("mutation" in from_members and "observer" in from_members,"bound notification lifetime")
    retire=unique(x for x in walk(bind) if x.get("kind")=="LambdaExpr")
    body=unique(retire["inner"][-1]["inner"])
    expect(body["inner"][0],("expireComposition","removed","added","this.previewDelivery"))
    expect(body["inner"][1],("this.clear",))
    disconnect,reset,empty=m["clear"]
    expect(disconnect,("disconnect","this.mutation"))
    expect(empty,("operator=","this.held",("defaultValue","QTextCursor")))
    returned(unique(m["logical"]),("if",("this.active","cursor"),"this.held","cursor"))
    stale, release, start, skip=m["advance"]
    checked(tuple(map(expr,stale["inner"]))==(("!",("this.active","cursor")),("this.clear",)),
            "retire detached selection")
    test, execute=release["inner"]
    expect(test,("restoreSelection",("!",("this.held.isNull",)),"writing","preview"))
    transfer, clear, result=execute["inner"]
    expect(transfer,("operator=","cursor","this.held"))
    expect(clear,("this.clear",))
    returned(result,("if","writing","Commit","Cancel"))
    test, execute=start["inner"]
    expect(test,("suspendSelection",("cursor.hasSelection",),"writing","preview"))
    hold, collapse, result=execute["inner"]
    expect(hold,("this.capture","cursor"))
    expect(collapse,("cursor.setPosition",("cursor.selectionStart",),"default"))
    returned(result,"Start")
    returned(skip,"Pass")
    f = editor_declaration("inputmethod.h","EditorInput::inputPlan","FunctionDecl","inputPlan")
    cursor, doc, size, plan, valid, *_ = unique(x for x in f["inner"] if x["kind"]=="CompoundStmt")["inner"]
    empty = ("defaultValue","std::optional<InputMethod::Plan>")
    checked(early(cursor,empty)==("cursor.isNull",) and early(valid,empty)==("!",("plan.operator bool",)),
            "empty IME coordinates")
    expect(init(doc,"doc"),("cursor.document",))
    expect(init(size,"size"),("-",("doc.characterCount",),"1"))
    expect(init(plan,"plan"),("resolve","size",("cursor.anchor",),("cursor.position",),
           ("event.replacementStart",),("event.replacementLength",),((("event.commitString",),"size"),),
           ((("event.preeditString",),"size"),)))

def delivery():
    # The non-body views must clear the preedit before restoring a
    # selection. A real replacement of equal text must leave this scope.
    r = editor_declaration("viewpoint.h","Rendering::ViewportControl","ClassTemplateDecl","ViewportControl")
    record = unique(n for n in r["inner"] if n.get("completeDefinition") and n["kind"]=="CXXRecordDecl")
    def method(name):
        f = unique(n for n in record["inner"] if n.get("name")==name)
        return unique(s for s in f["inner"] if s.get("kind")=="CompoundStmt")["inner"]
    returned(unique(method("inputCursor")), ("this.compositionSelection.logical",("this.textCursor",)))
    returned(unique(method("deliveringPreedit")), "this.preeditDelivery")
    locked, resolve, guard, _, caret, affected,refresh,writing, preview, step, activate, transient, send = method("inputMethodEvent")
    checked(tuple(map(expr,init(affected,"affected")["inner"]))==("cursor",("*","event")),"preedit display rows")
    scope,callback=init(refresh,"refresh")["inner"]
    expect(scope,"qScopeGuard")
    when,paint,layout=callback["inner"][-1]["inner"]
    checked(early(when,None)==("!",("affected.active",)),"only active composition rows")
    checked(any(n.get("member",n.get("name"))=="ensureBlockLayout" for n in walk(layout)),"restore source geometry")
    expect(init(preview,"preview"),("this.compositionSelection.preview",("&&",("!","writing"),
           ("!",((("event.preeditString",),"isEmpty"),)))))
    expect(paint,("this.refreshCompositionFormats","affected"))
    checked(early(locked,("event.ignore",))==("this.isReadOnly",),"IME enabled")
    expect(init(resolve,"plan"),("inputPlan",("this.inputCursor",),("*","event")))
    checked(early(guard,("event.ignore",))==("!","plan"),"validate before clearing preedit")
    expect(init(caret,"cursor"),("this.textCursor",))
    expect(init(writing,"writing"),("||",("!",((("event.commitString",),"isEmpty"),)),("plan.erased",)))
    expect(init(step,"step"),("this.compositionSelection.advance","cursor","writing",
           ("!",((("event.preeditString",),"isEmpty"),))))
    test, release, enter=activate["inner"]
    cancel=("operator==","step","Cancel")
    expect(test,("||",("operator==","step","Commit"),cancel))
    clear, scope, restore, stop=release["inner"]
    expect(init(clear,"clear"),("defaultValue","QInputMethodEvent"))
    guard, flush=scope["inner"]
    for decl,value in ((guard,True),(transient,("!","writing"))):
        args = init(decl,"transient","QScopedValueRollback<bool>")["inner"]
        checked(tuple(map(expr,args))==("this.preeditDelivery",value),"native delivery scope")
    source=(ROOT/"src/editor/viewpoint.h").read_bytes()
    for call,param in ((flush,("if",cancel,"event",("&","clear"))),(send,"event")):
        target, arg=call["inner"]
        first,last=target["range"]["begin"],target["range"]["end"]
        checked(source[first["offset"]:last["offset"]+last["tokLen"]]==b"Base::inputMethodEvent",
                "actual IME delivery")
        expect(arg,param)
    expect(restore, ("this.setTextCursor","cursor"))
    checked(early(stop,None)==cancel,"cancel cannot deliver a second event")
    begin,collapse=enter["inner"]
    expect(begin,("operator==","step","Start"))
    expect(unique(collapse["inner"]),("this.setTextCursor","cursor"))

    guard,busy,_,active,final=method("settlePreedit")
    checked(early(guard,None)==("!",("settle","this.settlingPreedit",("this.hasPreedit",))),
            "do not settle a recursive delivery")
    checked(tuple(map(expr,init(busy,"busy","QScopedValueRollback<bool>")["inner"]))==
            ("this.settlingPreedit",True),"settlement lifetime")
    focus=("operator==",("focusObject",),"this")
    expect(active["inner"][0],focus)
    ime,send,reset=active["inner"][1]["inner"]
    expect(init(ime,"ime"),("inputMethod",))
    expect(send,("ime.commit",))
    expect(reset["inner"][0],("resetOwner",("this.hasPreedit",),focus))
    expect(reset["inner"][1],("ime.reset",))
    expect(final["inner"][0],("this.hasPreedit",))
    cancellation,notify=final["inner"][1]["inner"]
    expect(init(cancellation,"cancel"),("defaultValue","QInputMethodEvent"))
    expect(notify,("sendEvent","this",("&","cancel")))
    # The event route must reach the same scope before the native mouse
    # handler or the focus change is allowed to move the caret.
    focus_gate=method("event")[0]["inner"]
    event=lambda key:("==",("event.type",),key)
    expect(focus_gate[0],("||",event("FocusAboutToChange"),event("FocusOut")))
    stop=focus_gate[1]["inner"][-1]
    expect(stop["inner"][0],("||",("!","focus"),("!=",("focus.reason",),"PopupFocusReason")))
    expect(stop["inner"][1],("this.settlePreedit",))
    pointer=method("viewportEvent")[0]["inner"]
    expect(pointer[0],("||",event("MouseButtonPress"),event("MouseButtonDblClick")))
    stop=pointer[1]["inner"][-1]
    expect(stop["inner"][1],("this.settlePreedit",))
    point=((("mouse.position",),"toPoint"),)
    expect(stop["inner"][0],("&&",("&&",("==",("mouse.button",),"LeftButton"),("this.hasPreedit",)),
          ("operator!=",((("this.cursorForPosition",point),"position"),),((("this.textCursor",),"position"),))))
    return """
Require TypingProgram.
Definition settlement nested initial (owner pending same remaining:bool) :=
 if TypingProgram.settle nested initial then
 (owner,andb owner (TypingProgram.resetOwner pending same),remaining)
 else (false,false,false).
"""
