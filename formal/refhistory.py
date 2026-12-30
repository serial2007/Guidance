"""Bind the sparse inverse plan to the production snapshot/restore calls.

The caller emits ordered, disjoint projection spans. The signed shifts
and growth are represented by their two endpoints; no intermediate
subtraction in Rocq is used for a negative value.
"""
if __package__:
    from .frames import methods, init, expect, early, arrow, returned
    from .viewport import checked, expr, strip, unique, walk
else:
    from frames import methods, init, expect, early, arrow, returned
    from viewport import checked, expr, strip, unique, walk


def groups(m):
    guard, prior, no, span, growth, loop, fold, sparse=m["foldDefinition"]
    checked(early(guard,None)==("||",("||",("!",("this.doc.operator bool",)),("this.past.isEmpty",)),
            "this.restoring"),"live owner")
    expect(init(prior,"prior"),("this.past.last",))
    checked(early(no,None)==("<","prior.block","0"),"full endpoint")
    checked([(v["name"],expr(unique(v["inner"]))) for v in span["inner"]]==[
        ("start",("qMin","first","prior.block")),
        ("stop",("qMax",("+","first","count"),("+","prior.block","prior.replaceCount")))],
        "input and definition union")
    expect(init(growth,"growth"),"0")
    expect(loop["inner"][1]["inner"][0]["inner"][-1],"rows")
    skip,low,high,increment=loop["inner"][-1]["inner"]
    end=("+","row.first","row.before")
    expect(skip["inner"][0],("||",(">=","row.first","stop"),("<=",end,"start")))
    checked(skip["inner"][1]["kind"]=="ContinueStmt","touching groups are separate")
    expect(low,("=","start",("qMin","start","row.first")))
    expect(high,("=","stop",("qMax","stop",end)))
    expect(increment,("+=","growth",("-","row.after","row.before")))
    width=("-","stop","start")
    locate=arrow("this.doc","findBlockByNumber")
    expect(fold,("this.foldProjection","start",width,("+",("+","1","growth"),("-",width,"count")),
                 ("closedRun",(locate,"start"),width)))
    expect(sparse,("this.foldDependents","rows"))
    gate, capture, destination, apply, ok=m["projectClosed"]
    checked(early(gate,False)==("||",("!",("closedRun",("next.begin",),("next.blockCount",))),
            ("!",("closedRun",(locate,"first"),"count"))),"paired closed runs")
    expect(init(capture,"part"),("capture","next","0","0","0",("next.blockCount",),"count",True))
    expect(destination,("=","part.block","first"))
    expect(apply,("part.restore",("this.doc.operator QTextDocument *",)))
    returned(ok,True)


def fold(m):
    transfer=m["foldProjection"]
    expect(transfer[-2],("operator=","prior",("move","expanded")))
    expect(transfer[-1],("=","prior.projectionWidth","count"))
    (guard,head,ordinary,begin,end,prepare,existing,reserve,shift,before,covered,
     prior,first,hole,keep,more,tail,unchanged,promote,drop,finish)=m["foldDependents"]
    checked(early(guard,None)==("||",("||",("||",("rows.isEmpty",),("!",("this.doc.operator bool",))),
            ("this.past.isEmpty",)),"this.restoring"),"live command")
    expect(init(head,"prior"),("this.past.last",))
    checked(early(ordinary,None)==("||",("||",("||",("<","prior.block","0"),
           ("prior.geometry.operator bool",)),("prior.version.operator bool",)),
           ("prior.reload.operator bool",)),"only ordinary row edits")
    expect(init(begin,"at"),("rows.cbegin",))
    expect(init(end,"last"),("rows.cend",))
    expect(init(prepare,"parts"),("make_shared",))
    expect(init(existing,"existing"),("if",("prior.siblings.operator bool",),
           (arrow("prior.siblings","size"),),"0"))
    expect(init(shift,"shift"),"0")
    def through(loop, bound):
        test,action=loop["inner"]
        checked(loop["kind"]=="WhileStmt","consume each candidate once")
        expect(test,("&&",("operator!=","at","last"),("<",arrow("at","first"),bound)))
        return action
    take=unique(init(before,"before")["inner"][-1]["inner"])
    row,capture,rebase,append=through(take,"limit")["inner"]
    expect(init(row,"span"),("operator*",("operator++","at","0")))
    doc=("this.doc.operator QTextDocument *",)
    expect(init(capture,"extra"),("capture",doc,"span.first","0","0","span.before","span.after",
            ("closedRun",(arrow("this.doc","findBlockByNumber"),"span.first"),"span.before")))
    expect(rebase,("=","extra.block",("-","span.first","shift")))
    expect(append,(arrow("parts","push_back"),("move","extra")))
    width,stop,advance,update=init(covered,"covered")["inner"][-1]["inner"]
    expect(init(width,"width"),("if","part.projectionWidth","part.projectionWidth","part.replaceCount"))
    expect(init(stop,"stop"),("+",("+","part.block","shift"),"width"))
    expect(through(advance,"stop"),("operator++","at"))
    expect(update,("=","shift",("-","stop",("+","part.block","part.count"))))
    size=(arrow("parts","size"),)
    expect(prior,("operator()","before","prior.block"))
    expect(init(first,"primary"),size)
    expect(hole,(arrow("parts","emplace_back"),))
    expect(keep,("operator()","covered","prior"))
    expect(more["inner"][0],("prior.siblings.operator bool",))
    siblings=unique(more["inner"][1]["inner"])["inner"]
    expect(siblings[1]["inner"][0]["inner"][-1],("operator*","prior.siblings"))
    checked(list(map(expr,siblings[-1]["inner"]))==[
        ("operator()","before",("+","part.block","shift")),
        (arrow("parts","push_back"),"part"),("operator()","covered","part")],"merge on live ranks")
    expect(tail,("operator()","before",(arrow("this.doc","blockCount"),)))
    checked(early(unchanged,None)==("==",size,("+","existing","1")),"no extra spans")
    expect(promote["inner"][0],"primary")
    checked(list(map(expr,promote["inner"][1]["inner"]))==[
        ("prior.swapFragment",(arrow("parts","at"),"primary")),
        ("prior.swapFragment",(arrow("parts","front"),))],"move the fragment, never its owner")
    expect(drop,(arrow("parts","erase"),(arrow("parts","begin"),)))
    expect(finish,("operator=","prior.siblings",("move","parts")))
    # This list is exhaustive. Adding, e.g., the anchor or the input
    # epoch to any swap breaks the metadata preservation argument.
    keys=("block","count","replaceCount","projectionWidth","content","format","initial",
          "leadingList","items","closed","parkedFragment","fragmentUnits")
    use,*swaps=m["swapFragment"]
    checked(use["kind"]=="DeclStmt" and unique(use["inner"])["kind"]=="UsingDecl" and
           list(map(expr,swaps))==[("swap","this."+key,"other."+key) for key in keys],
           "snapshot data only")


def inverse(step):
    lam=unique(n for n in walk(step[16]) if n.get("kind")=="LambdaExpr")
    case=lam["inner"][-1]["inner"]
    expect(case[2]["inner"][-1]["inner"][0],("=","inverse",
           ("capture","this.doc","target.block",("cursor.anchor",),("cursor.position",),
            "target.replaceCount","target.count","target.closed")))
    guard,body=case[3]["inner"]
    expect(guard,("target.siblings.operator bool",))
    _,_,shift,end,loop,issue=body["inner"]
    expect(init(shift,"shift"),("-","target.replaceCount","target.count"))
    expect(init(end,"end"),("+","target.block","target.count"))
    expect(loop["inner"][1]["inner"][0]["inner"][-1],("operator*","target.siblings"))
    at,reject,save,advance,stop=loop["inner"][-1]["inner"]
    expect(init(at,"first"),("+","part.block","shift"))
    guard=early(reject,False)
    checked(guard[1][1][1][1][1]==("<","part.block","end"),"ordered nonoverlapping targets")
    expect(save,(arrow("others","push_back"),("capture",("this.doc.operator QTextDocument *",),
          "first","0","0","part.replaceCount","part.count","part.closed")))
    expect(advance,("+=","shift",("-","part.replaceCount","part.count")))
    expect(stop,("=","end",("+","part.block","part.count")))
    expect(issue,("operator=","inverse.siblings",("move","others")))
    restore,more=step[33]["inner"][-2:]
    expect(restore,("restore","state"))
    expect(more["inner"][0],("state.siblings.operator bool",))
    loop=more["inner"][1]["inner"]
    expect(loop[1]["inner"][0]["inner"][-1],("operator*","state.siblings"))
    expect(loop[-1],("restore","part"))


def extract_ref_history():
    m=methods("editor/undohistory.h","UndoHistory",{
        "foldProjection":4,"foldDependents":1,"foldDefinition":3,"projectClosed":3,"step":2})
    m.update(methods("editor/undohistory.h","UndoHistory::State",{"swapFragment":1}))
    groups(m)
    fold(m)
    inverse(m["step"])
    return program


program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender.
Set Implicit Arguments.
Record Group := group { left:nat; beforeCount:nat; afterCount:nat }.
Definition right g:=left g+beforeCount g.
Record Cover := cover { lo:nat; hi:nat; removed:nat; produced:nat }.
Definition seed first count prior replace :=
  cover (Nat.min first prior) (Nat.max (first+count) (prior+replace)) 0 0.
Definition outside c g :=
  orb (Nat.leb (hi c) (left g)) (Nat.leb (right g) (lo c)).
Definition widen c g :=
  cover (Nat.min (lo c) (left g)) (Nat.max (hi c) (right g))
        (removed c+beforeCount g) (produced c+afterCount g).
Definition advance c g:=if outside c g then c else widen c g.
Fixpoint folded c groups:=
  match groups with []=>c | g::rest=>folded (advance c g) rest end.
Definition replacementSize count c :=
  (1+produced c+(hi c-lo c-count))-removed c.
Definition independent c g :=
  orb (Nat.ltb (left g) (lo c)) (Nat.leb (hi c) (left g)).
Fixpoint retainedGroups c groups:=
  match groups with
  | []=>[]
  | g::rest=>let tail:=retainedGroups c rest in
    if independent c g then g::tail else tail
  end.
Definition installClosed parsed live:=andb parsed live.
(* The one-row corollary uses a canonical set independently of the
   caller's enumeration. The native consumer receives ordered groups. *)
Fixpoint sortedInsert n (xs:list nat) :=
  match xs with
  | []=>[n]
  | x::rest=>if Nat.ltb n x then n::xs else
             if Nat.eqb n x then xs else x::sortedInsert n rest
  end.
Fixpoint canonical (queries:list (option nat)) :=
  match queries with
  | []=>[]
  | None::tail=>canonical tail
  | Some x::tail=>sortedInsert x (canonical tail)
  end.
Definition freeRank start stop limit n :=
  andb (Nat.ltb n limit) (orb (Nat.ltb n start) (Nat.leb stop n)).
Fixpoint accepted start stop limit ranks :=
  match ranks with
  | []=>[]
  | x::xs=>let rest:=accepted start stop limit xs in
           if freeRank start stop limit x then x::rest else rest
  end.
Definition extraRanks start width limit queries :=
  accepted start (start+width) limit (canonical queries).
(* Signed shift = currentBase - savedBase. Before a restore, capture
   all inverse blocks in the unchanged current document. *)
Definition rebased currentBase savedBase point := savedBase+(point-currentBase).
Record Span (A:Type) := span { rank:nat; prior:list A; replacing:nat }.
Arguments span {A} _ _ _.
Fixpoint captureInverse {A} savedBase currentBase (parts:list (Span A)) (doc:list A) :=
  match parts with
  | []=>[]
  | s::tail=>let p:=rebased savedBase currentBase (rank s) in
      span p (firstn (replacing s) (skipn p doc)) (length (prior s)) ::
      captureInverse (rank s+length (prior s)) (p+replacing s) tail doc
  end.
Fixpoint replayParts {A} (parts:list (Span A)) (doc:list A) :=
  match parts with
  | []=>doc
  | s::tail=>let p:=rank s in
      replayParts tail (firstn p doc++prior s++skipn (p+replacing s) doc)
  end.
Definition attach {A Meta:Type} (meta:Meta) (head:A) (earlier later:list A) :=
  match earlier with
  | []=>(meta,head,later)
  | x::rest=>(meta,x,rest++head::later)
  end.
"""
