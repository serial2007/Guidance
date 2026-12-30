"""Source ownership, candidate filtering and ordered projection of a
completed reference definition. Qt observations (including the parsed
single-block result) are explicit inputs. The target of every write and
the chronology of all changes are checked on the actual Clang AST.
"""
if __package__:
    from .frames import init, expect, early, arrow
    from .viewport import checked, editor_declaration, expr, lower, unique, strip
else:
    from frames import init, expect, early, arrow
    from viewport import checked, editor_declaration, expr, lower, unique, strip


def bindings(node):
    return [(n["name"],expr(unique(n["inner"]))) for n in node["inner"]]


def cell(name):
    return ((("construct","QTextCursor",name),"currentTable"),)


def candidates(visit):
    selector, doc, visitor=strip(visit)["inner"]
    expect(selector,"this.blockSummary.visitReferenceCandidates")
    expect(doc,"doc")
    body=strip(visitor)["inner"][-1]
    (excluded,table,region,choose,read,inspect,parse,empty,begin,same,format_,log,store)=body["inner"]
    excluded=lower(early(excluded,None),{
        ("operator==","b","definition"):"isDefinition", ("code","b"):"inCode"})
    expect(init(table,"table"),cell("b"))
    expect(init(region,"range"),("defaultValue","Logical::BodyOwners::Slice"))
    grid,field,line=choose["inner"]
    expect(grid,"table")
    find,owner,gate,assign=field["inner"]
    at=("b.position",)
    stop=("-",("+",at,("b.length",)),"1")
    expect(init(find,"cell"),("table.cellAt",at))
    expect(init(owner,"field"),("this.bodyOwners.cellParagraph","this.markdown","this.bodyBaseline.visible",
                                 ("*","table"),"cell",at))
    rejectCell=lower(early(gate,None),{("field.operator bool",):"bound",
           ("!=",(arrow("field","body"),"first"),at):"(negb begins)",
           ("!=",(arrow("field","body"),"last"),stop):"(negb ends)"})
    expect(assign,("operator=","range",arrow("field","raw")))
    owner,gate,assign=line["inner"]
    expect(init(owner,"line"),("this.bodyOwners.lineAt",at))
    rejectLine=lower(early(gate,None),{("line.operator bool",):"bound",arrow("line","fence"):"fenced",
           ("!=",(arrow("line","body"),"first"),at):"(negb begins)",
           ("!=",(arrow("line","body"),"last"),stop):"(negb ends)"})
    expect(assign,("operator=","range",arrow("line","raw")))
    expect(init(read,"source"),((("construct","QStringView","this.markdown"),"sliced"),
           "range.first",("-","range.last","range.first")))
    noBracket=lower(early(inspect,None),{("source.contains","91","default"):"(bracket spelling)"})
    expect(init(parse,"next"),("this.readRepair","b",("source.toString",),("!=","table","nullptr")))
    first=(arrow("next","begin"),)
    rejectResult=lower(early(empty,None),{("next.operator bool",):"decoded",
        ("!=",(arrow("next","blockCount"),),"1"):"(negb (Nat.eqb blocks 1))",
        ("sourceLine",first):"stillBroken"})
    expect(init(begin,"fresh"),first)
    unchanged=lower(early(same,None),{
        ("sourceLine","b"):"wasBroken", ("operator==",("fresh.text",),("b.text",)):"equalText",
        ("this.sameInlineContent","b","fresh"):"equalStyle"})
    expect(format_["inner"][0],("!",("sourceLine","b")))
    expect(format_["inner"][1],((("construct","QTextCursor","fresh"),"setBlockFormat"),("b.blockFormat",)))
    rank=("b.blockNumber",)
    expect(log,("rows.append",rank))
    write=expr(store)
    checked(write[0]=="updates.append" and write[1][:4]==("fields",rank,rank,("move","next")) and
            all(x=="fieldDefault" or x[0]=="defaultValue" for x in write[1][4:]),
            "the sole replacement has exactly the captured row and no added paragraphs")
    return f"""
Fixpoint bracket (s:Text) :=
  match s with []=>false | x::xs=>orb (Nat.eqb x 91) (bracket xs) end.
Definition admissible (isDefinition inCode table bound begins ends fenced:bool)
  spelling (decoded:bool) blocks (stillBroken wasBroken equalText equalStyle:bool) :=
  if {excluded} then false
  else if (if table then {rejectCell} else {rejectLine}) then false
  else if {noBracket} then false
  else if {rejectResult} then false
  else negb {unchanged}.
"""


def flow(m):
    (doc,def_,updates,rows,visit,neighbours,left,right,extent,fold,extras,mirror,loop,
     current,start,stop,retained,style,initial,cursor,first,last,begin,cut,block,marker,
     end,remove,reindex,gutter,layout,invalidate,bind,context)=m
    expect(init(doc,"doc"),("this.page.document",))
    expect(init(def_,"def"),("definition.blockNumber",))
    expect(init(updates,"updates"),("defaultValue","QVector<SectionReplacement>"))
    expect(init(rows,"rows"),("defaultValue","QVector<int>"))
    rules=candidates(visit)
    checked(bindings(neighbours)==[("prior",("definition.previous",)),("following",("definition.next",))],
            "observe real neighbours before reflow")
    chooseLeft=lower(expr(init(left,"left")),{("prior.isValid",):"priorValid",cell("prior"):"priorCell"})
    chooseRight=lower(expr(init(right,"right")),{"left":"useLeft", ("following.isValid",):"nextValid",
                                                  cell("following"):"nextCell"})
    bitL=("construct","int","left")
    bitR=("construct","int","right")
    either=("||","left","right")
    checked(bindings(extent)==[("start",("-","def",bitL)),
        ("count",("+","1",("construct","int",either)))],"snapshot the definition plus at most one neighbour")
    expect(fold,("this.page.history.foldProjection","start","count","1",
                 ("closedRun",("doc.findBlockByNumber","start"),"count")))
    expect(extras,("this.page.history.foldDependents","rows"))
    expect(init(mirror,"visible"),"this.bodyBaseline.visible.text")
    firstIt,_,test,step,body=loop["inner"]
    expect(init(firstIt,"it"),("updates.crbegin",))
    expect(test,("operator!=","it",("updates.crend",)))
    expect(step,("operator++","it"))
    locate,bounds,replace,text,notify=body["inner"]
    expect(init(locate,"block"),("doc.findBlockByNumber",arrow("it","start")))
    checked(bindings(bounds)==[("at",("block.position",)),("removed",("-",("block.length",),"1"))],
            "replace body only, retain separator")
    expect(replace,("this.replaceSection",("operator*","it"),False))
    expect(text,("visible.replace","at","removed",(arrow("it","text"),)))
    chars=(arrow(arrow("it","document"),"characterCount"),)
    expect(notify,("this.page.codeScroll.fences.change","doc","at",("-",chars,"1")))
    expect(init(current,"current"),("doc.findBlockByNumber","def"))
    pos=("current.position",)
    expect(init(start,"at"),("-",pos,bitL))
    expect(init(stop,"stop"),("+",("-",("+",pos,("current.length",)),"1"),bitR))
    expect(init(retained,"retained"),("if","left",("current.previous",),("current.next",)))
    expect(init(style,"format"),("if",either,("retained.blockFormat",),("standardParagraphFormat","doc")))
    expect(init(initial,"marker"),("if",either,("retained.charFormat",),("rect",)))
    expect(init(cursor,"remove"),"doc")
    expect(first,("remove.setPosition","at","default"))
    expect(last,("remove.setPosition","stop","KeepAnchor"))
    expect(begin,("remove.beginEditBlock",))
    expect(cut,("remove.removeSelectedText",))
    for name,stmt,value in [("blockFormat",block,"format"),("blockCharFormat",marker,"marker")]:
        expect(stmt["inner"][0],("operator!=",("remove."+name,),value))
        expect(stmt["inner"][1],("remove.set"+name[0].upper()+name[1:],value))
    expect(end,("remove.endEditBlock",))
    expect(remove,("visible.remove","at",("-","stop","at")))
    expect(reindex,("this.page.codeScroll.fences.change","doc","at","0"))
    expect(gutter,("this.page.updateCodeGutter",))
    expect(layout,("this.page.reflowLayout",))
    expect(invalidate,("this.draft.invalidate",))
    expect(bind,("this.deferBodyExport","visible","default"))
    expect(context,("this.updateContext",))
    return """From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations RefHistoryProgram RefHistory.
Set Implicit Arguments.
""" + rules + f"""
Definition pickLeft (priorValid priorCell:bool) := {chooseLeft}.
Definition pickRight (useLeft nextValid nextCell:bool) := {chooseRight}.
""" + machine


def extract_ref_projection():
    d=editor_declaration("editor.h","Editor::installDefinition","CXXMethodDecl","installDefinition")
    return flow(unique(node["inner"] for node in d["inner"] if node["kind"]=="CompoundStmt"))




machine="""(* A block's body excludes the trailing structural unit. Every block
   has its own snapshot of inline runs, paragraph and marker. *)
Record Block := block {
  units:Text; inlineData:Text; paragraph:nat; initial:nat
}.
Record Candidate := candidate {
  visited:bool; definition:bool; inCode:bool; grid:bool;
  bound:bool; fenced:bool; first:nat; stop:nat; bodyStart:nat;
  rawStart:nat; rawEnd:nat; previous:Block;
  decoded:bool; blocks:nat; broken:bool; repaired:bool; fresh:Block;
  sameInline:bool; boundaryUnit:nat
}.
Definition sourceField source c :=
  selected source (rawStart c) (rawEnd c-rawStart c).
Definition accepts source c :=
  andb (visited c)
      (admissible (definition c) (inCode c) (grid c) (bound c)
      (Nat.eqb (first c) (bodyStart c))
      (Nat.eqb (stop c) (bodyStart c+length (units (previous c))))
      (fenced c) (sourceField source c) (decoded c) (blocks c)
      (broken c) (repaired c) (same (units (fresh c)) (units (previous c))) (sameInline c)).
Definition resultBlock c :=
  let b:=fresh c in
  if repaired c then b else block (units b) (inlineData b) (paragraph (previous c)) (initial b).
Definition result source c := if accepts source c then resultBlock c else previous c.

Record Job := job { index:nat; begin:nat; removed:nat; replacement:Block }.
Definition rowBody c := units (previous c).
Definition priorText c := rowBody c++[boundaryUnit c].
Definition finalText source c := units (result source c)++[boundaryUnit c].
Fixpoint gather source n p cs :=
  match cs with
  | []=>[]
  | c::rest=>
    let following:=gather source (S n) (p+length (priorText c)) rest in
    if accepts source c
    then job n p (length (rowBody c)) (resultBlock c)::following
    else following
  end.
(* The C++ loop starts at crbegin. All changes strictly to the right
   are complete before the next job uses the old coordinate. *)
Fixpoint applyReverse (jobs:list Job) visible :=
  match jobs with
  | []=>visible
  | j::xs=>splice (applyReverse xs visible) (begin j) (removed j) (units (replacement j))
  end.

Inductive Seam := Previous (p:Candidate) | Following (p:Candidate) | Root.
Definition available (x:option Candidate) := match x with None=>false | _=>true end.
Definition inTable (x:option Candidate) := match x with Some c=>grid c | _=>false end.
Definition chooseSeam p f :=
  let l:=pickLeft (available p) (inTable p) in
  let r:=pickRight l (available f) (inTable f) in
  match p,f with
  | Some a,Some b=>if l then Previous a else if r then Following b else Root
  | Some a,None=>if l then Previous a else Root
  | None,Some b=>if r then Following b else Root
  | None,None=>Root
  end.
Definition leftWidth edge := match edge with Previous _=>1 | _=>0 end.
Definition rightWidth edge := match edge with Following _=>1 | _=>0 end.
Definition firstRow edge n := n-leftWidth edge.
Definition covered edge := match edge with Root=>1 | _=>2 end.
Definition removeInk edge position count visible :=
  let a:=position-leftWidth edge in
  let z:=position+count+rightWidth edge in
  splice visible a (z-a) [].
Definition retained source standard edge :=
  match edge with
  | Previous c | Following c=>result source c
  | Root=>block [] [] standard 0
  end.

(* One sparse step. The adjacent row absorbed in the principal interval
   retains its projected data but is not separately captured a second time. *)
Definition includeUnchanged (x:Block) (tail:Schedule Block) :=
  match tail with
  | End rest=>End (x::rest)
  | Change gap old live final more=>Change (x::gap) old live final more
  end.
Fixpoint addClients source cs tail :=
  match cs with
  | []=>tail
  | c::rest=>
    let next:=addClients source rest tail in
    if accepts source c
    then Change [] [previous c] [previous c] [resultBlock c] next
    else includeUnchanged (previous c) next
  end.
Definition centre edge d :=
  match edge with
  | Previous c=>previous c::d::[]
  | Following c=>d::previous c::[]
  | Root=>[d]
  end.
Definition historyPlan source standard edge before typed prefix suffix :=
  addClients source prefix
   (Change [] (centre edge before) (centre edge typed) [retained source standard edge]
    (addClients source suffix (End []))).

Inductive Event :=
  | Fold (start count after:nat) | Dependents (ranks:list nat)
  | ReplaceBlock (rank:nat) | UpdateText (offset erase insert:nat)
  | UpdateIndex (offset width:nat) | Remove (first past:nat)
  | SetFormat (style marker:nat) | RefreshGutter | Reflow | Invalidate | Bind | SyncTools.
Definition jobEvents j :=
  let size:=length (units (replacement j)) in
  ReplaceBlock (index j)::UpdateText (begin j) (removed j) size::UpdateIndex (begin j) size::[].
Fixpoint reverseEvents js :=
  match js with []=>[] | j::rest=>reverseEvents rest++jobEvents j end.
Definition trace source standard edge def js position count :=
  let a:=position-leftWidth edge in
  let z:=position+count+rightWidth edge in
  let b:=retained source standard edge in
  Fold (firstRow edge def) (covered edge) 1 :: Dependents (map index js) ::
  reverseEvents js ++
  Remove a z :: SetFormat (paragraph b) (initial b) :: UpdateText a (z-a) 0 ::
  UpdateIndex a 0 :: RefreshGutter :: Reflow :: Invalidate :: Bind :: SyncTools :: [].
"""
