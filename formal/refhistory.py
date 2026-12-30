"""Bind the sparse inverse plan to the production snapshot/restore calls.

The caller emits ordered, disjoint projection spans. The signed shifts
and growth are represented by their two endpoints; no intermediate
subtraction in Rocq is used for a negative value.
"""
if __package__:
    from .references import inline_guard
    from .frames import methods, init, expect, early, arrow, returned
    from .viewport import checked, expr, strip, unique, walk, editor_declaration, lower
else:
    from references import inline_guard
    from frames import methods, init, expect, early, arrow, returned
    from viewport import checked, expr, strip, unique, walk, editor_declaration, lower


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
    expect(init(transfer[13],"range"),("capture",("this.doc.operator QTextDocument *",),
           "first","0","0","count","1","closed"))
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
    _,_,saved,live,loop,issue=body["inner"]
    expect(init(saved,"savedEnd"),("+",("construct","qint64","target.block"),"target.count"))
    expect(init(live,"liveEnd"),("+",("construct","qint64","target.block"),"target.replaceCount"))
    expect(loop["inner"][1]["inner"][0]["inner"][-1],("operator*","target.siblings"))
    order,at,reject,save,advance,stop=loop["inner"][-1]["inner"]
    checked(early(order,False)==("<","part.block","savedEnd"),"ordered nonoverlapping targets")
    expect(init(at,"first"),("+","liveEnd",("-","part.block","savedEnd")))
    first=("construct","int","first")
    doc=("this.doc.operator QTextDocument *",)
    checked(early(reject,False)==("||",("||",("<","first","0"),
            (">=","first",(arrow("this.doc","blockCount"),))),
            ("!",("part.canReplace",doc,first))),"validate sibling before narrowing and capture")
    expect(save,(arrow("others","push_back"),("capture",doc,
          first,"0","0","part.replaceCount","part.count","part.closed")))
    expect(advance,("=","savedEnd",("+",("construct","qint64","part.block"),"part.count")))
    expect(stop,("=","liveEnd",("+","first","part.replaceCount")))
    expect(issue,("operator=","inverse.siblings",("move","others")))
    restore,more=step[34]["inner"][-2:]
    expect(restore,("restore","state"))
    expect(more["inner"][0],("state.siblings.operator bool",))
    loop=more["inner"][1]["inner"]
    expect(loop[1]["inner"][0]["inner"][-1],("operator*","state.siblings"))
    expect(loop[-1],("restore","part"))


def local_lists(scan,m):
    # List membership is ordered by document rank. At the first hit in
    # this window, the first/last queries therefore test for occurrences
    # on either outside edge. Only an accepted owner enters the set.
    guard,root,start,owners,loop,result=scan
    checked(early(guard,False)==("||",("!",("first.isValid",)),("<=","count","0")),
            "nonempty range")
    expect(init(root,"root"),((("first.document",),"rootFrame"),))
    expect(init(start,"start"),("first.blockNumber",))
    expect(init(owners,"owners"),("defaultValue","QSet<const QTextList *>"))
    index,_,limit,step,body=loop["inner"]
    expect(init(index,"i"),"0")
    expect(limit,("<","i","count"))
    expect(step,(",",("++","i"),("operator=","first",("first.next",))))
    frame,images,owner,host=body["inner"]
    checked(early(frame,False)==("||",("!",("first.isValid",)),
           ("!=",((("construct","QTextCursor","first"),"currentFrame"),),"root")),"root rows only")
    bad=lower(inline_guard(images),{(">=",("f.objectIndex",),"0"):"indexed",
           ("!=",("f.objectType",),"NoObject"):"object",("f.isImageFormat",):"image"})
    expect(init(owner,"list"),("first.textList",))
    test,range_,other=host["inner"]
    expect(test,"list")
    skip,deny,add=range_["inner"]
    expect(skip["inner"][0],("owners.contains","list"))
    checked(skip["inner"][1]["kind"]=="ContinueStmt","owner checked once")
    last=((("list.item",("-",("list.count",),"1")),"blockNumber"),)
    overlap=lower(early(deny,False),{("operator!=",("list.item","0"),"first"):"earlier",
               (">=",("-",last,"start"),"count"):"later"})
    expect(add,("owners.insert","list"))
    expect(other["inner"][0],(">=",((("first.blockFormat",),"objectIndex"),),"0"))
    returned(unique(other["inner"][1]["inner"]),False)
    returned(result,True)
    save=m["capture"][3]["inner"][1]["inner"][3]["inner"][-1]["inner"]
    item,mark,runs,write=save
    checked(expr(init(item,"item"))[:3]==("fields",("b.blockFormat",),
            ((("construct","QTextCursor","b"),"blockCharFormat"),)),"all paragraph properties")
    expect(mark["inner"][0],"closed")
    name,first,format_=unique(mark["inner"][1]["inner"])["inner"]
    expect(init(name,"list"),("b.textList",))
    expect(first,("&&","list",("operator==",("list.item","0"),"b")))
    expect(format_,("operator=","item.beginList",("list.format",)))
    append,pair=strip(runs["inner"][-1])["inner"]
    expect(append,"item.runs.append")
    checked(list(map(expr,strip(pair)["inner"]))==[((("it.fragment",),"text"),),
            ((("it.fragment",),"charFormat"),)],"text and style together")
    expect(write,("state.items.append",("move","item")))
    test,rebuild,_=m["restore"][5]["inner"]
    expect(test,("!",("this.items.isEmpty",)))
    table,entries=rebuild["inner"]
    expect(init(table,"groups"),("defaultValue","QHash<int, int>"))
    expect(entries["inner"][1]["inner"][0]["inner"][-1],"this.items")
    props,key,route,first,create,ink=entries["inner"][-1]["inner"]
    expect(init(props,"bf"),"item.format")
    expect(init(key,"owner"),("bf.objectIndex",))
    expect(route,("bf.setObjectIndex",("if","this.closed",("groups.value","owner",("-","1")),"index")))
    guard,initial,more=first["inner"]
    expect(guard,("==",("&","item"),("&",("this.items.first",))))
    checked(list(map(expr,initial["inner"]))==[("c.setBlockFormat","bf"),
            ("c.setBlockCharFormat","item.initial")],"initial paragraph")
    expect(unique(more["inner"]),("c.insertBlock","bf","item.initial"))
    expect(create["inner"][0],("item.beginList.operator bool",))
    expect(create["inner"][1],("groups.insert","owner",
           ((("c.createList",("operator*","item.beginList")),"objectIndex"),)))
    expect(ink["inner"][1]["inner"][0]["inner"][-1],"item.runs")
    expect(ink["inner"][-1],("c.insertText",("run.first.get",),"run.second"))
    return f"""Module LocalLists.
Definition badObject (indexed object image:bool) := {bad}.
Definition crosses (earlier later:bool) := {overlap}.
""" + list_program


def reference_format(body):
    # Comparing owner indices across documents is meaningless. Normalize
    # the first item relative to the old window; a negative difference
    # cannot match a rank in the detached destination.
    groups,kind,identity,old,fresh,role,local,update,ok=body
    checked([(v["name"],expr(unique(v["inner"]))) for v in groups["inner"]]==[
        ("a",("old.textList",)),("b",("fresh.textList",))],"two local memberships")
    checked(early(kind,False)==("!=",("construct","bool","a"),("construct","bool","b")),
        "both rows have the same list role")
    first=lambda owner: (((owner+".item","0"),"blockNumber"),)
    changed=lower(early(identity,False),{"a":"listed",
           ("!=",("a.count",),("b.count",)):"(negb sameSize)",
           ("operator!=",("a.format",),("b.format",)):"(negb sameStyle)",
           ("!=",("-",first("a"),("start.blockNumber",)),first("b")):
                "(negb (Nat.eqb oldFirst (base+newFirst)))"})
    expect(init(old,"format"),("old.blockFormat",))
    expect(init(fresh,"local"),("fresh.blockFormat",))
    tests={("!=" ,("format."+key,),("local."+key,)):"(negb same"+key.title()+")"
           for key in ("indent","marker","headingLevel")}
    tests[("!=",("format.intProperty","BlockQuoteLevel"),("local.intProperty","BlockQuoteLevel"))]="(negb sameQuote)"
    for key in ("horizontalRule","code"):
        tests[("!=",(key,"old"),(key,"fresh"))]="(negb same"+key.title()+")"
    structural=lower(early(role,False),tests)
    expect(local,("format.setObjectIndex",("local.objectIndex",)))
    expect(update,((("construct","QTextCursor","fresh"),"setBlockFormat"),"format"))
    returned(ok,True)
    return f"""
Module ReferenceFormat.
Definition structure (listed alsoListed:bool) oldFirst base newFirst
    (sameSize sameStyle sameIndent sameMarker sameHeadinglevel sameQuote sameHorizontalrule sameCode:bool) :=
  if (if listed then alsoListed else negb alsoListed) then
    if {changed} then false else negb {structural}
  else false.
Definition retained (compatible:bool) (old fresh:Text) (local:option nat) :=
  (if compatible then old else fresh,local).
End ReferenceFormat.
"""


def extract_ref_history():
    m=methods("editor/undohistory.h","UndoHistory",{
        "foldProjection":4,"foldDependents":1,"foldDefinition":3,"projectClosed":3,"step":2})
    m.update(methods("editor/undohistory.h","UndoHistory::State",{"swapFragment":1,"capture":7,"restore":1}))
    scan=editor_declaration("undohistory.h","EditHistory::closedRun","FunctionDecl","closedRun")
    groups(m)
    fold(m)
    inverse(m["step"])
    context=editor_declaration("editor.h","Editor::retainReferenceFormat","CXXMethodDecl","retainReferenceFormat")
    return (program+local_lists(unique(n["inner"] for n in scan["inner"] if n["kind"]=="CompoundStmt"),m)
            +reference_format(unique(n["inner"] for n in context["inner"] if n["kind"]=="CompoundStmt")))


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

list_program="""(* Qt orders a list's members by document rank. Earlier and later
   below mean membership in the complementary prefix and suffix.
   Each fresh object's name is its creation rank. Absolute Qt indices
   remain private to the owning document. *)
Record Item := item {
  groupKey : option nat; paragraphStyle : Text; markerStyle : Text;
  fragments : list (Text*Text); validRoot : bool; foreignObject : bool
}.
Fixpoint has key (keys:list nat) :=
  match keys with []=>false | k::ks=>orb (Nat.eqb key k) (has key ks) end.
Fixpoint keys (xs:list Item) :=
  match xs with []=>[] | x::tail=>match groupKey x with
  | None=>keys tail | Some k=>k::keys tail end end.
Definition localTo pre post k := negb (crosses (has k (keys pre)) (has k (keys post))).
Definition safeItem u := andb (validRoot u) (negb (foreignObject u)).
Fixpoint inspect pre post seen xs :=
  match xs with []=>true | x::rest=>
    if safeItem x then
      match groupKey x with
      | None=>inspect pre post seen rest
      | Some k=>if has k seen then inspect pre post seen rest
                else if localTo pre post k then inspect pre post (k::seen) rest
                     else false
      end
    else false
  end.
Definition complete pre xs post :=
  match xs with []=>false | _=>inspect pre post [] xs end.
Record Entry := entry { saved:Item; create:bool }.
Fixpoint capture seen xs :=
  match xs with []=>[] | x::rest=>
    match groupKey x with
    | None=>entry x false::capture seen rest
    | Some k=>if has k seen then entry x false::capture seen rest
              else entry x true::capture (k::seen) rest
    end
  end.
Fixpoint lookup k names : option nat :=
  match names with []=>None | x::rest=>
    if Nat.eqb k x then Some (length rest) else lookup k rest end.
Definition assign x k :=
  item k (paragraphStyle x) (markerStyle x) (fragments x) (validRoot x) (foreignObject x).
Fixpoint restore names entries : list nat*list Item :=
  match entries with []=>(names,[]) | e::tail=>
    let x:=saved e in
    let '(table,slot):=match groupKey x with
      | None=>(names,None)
      | Some k=>if create e then (k::names,Some (length names)) else (names,lookup k names)
      end in
    let '(final,output):=restore table tail in (final,assign x slot::output)
  end.
End LocalLists.
"""
