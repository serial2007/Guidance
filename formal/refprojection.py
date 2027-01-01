"""Source ownership, candidate filtering and ordered projection of a
completed reference definition. Qt observations (including the locally
parsed group) are explicit inputs. The target of every write and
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
    (excluded,initial,table,region,choose,read,inspect,parse,count,empty,begin,same,log,store)=body["inner"]
    ordinal=("b.blockNumber",)
    def within(rank):
        return ("&&",(">=",rank,"def"),("<",rank,("+","def","declared")))
    excluded=lower(early(excluded,None),{
        ("<=",ordinal,"seen"):"covered",within(ordinal):"isDefinition",("code","b"):"inCode"})
    checked(bindings(initial)==[("start","b"),("stop","b")],"initial scope")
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
    fn, own, emptyOwner, seed, left, right, claim=line["inner"]
    excludedRow,owner,gate,assign=init(fn,"bound")["inner"][-1]["inner"]
    blank=("defaultValue","std::optional<Logical::BodyOwners::Slice>")
    excludedEdge=lower(early(excludedRow,blank),{
        ("row.isValid",):"valid",cell("row"):"table",("code","row"):"inCode",
        within(("row.blockNumber",)):"isDefinition"})
    point=("row.position",)
    expect(init(owner,"line"),("this.bodyOwners.lineAt",point))
    rejectLine=lower(early(gate,blank),{("line.operator bool",):"bound",arrow("line","fence"):"fenced",
           ("!=",(arrow("line","body"),"first"),point):"(negb begins)",
           ("!=",(arrow("line","body"),"last"),("-",("+",point,("row.length",)),"1")):"(negb ends)"})
    expect(unique(assign["inner"]),arrow("line","raw"))
    expect(init(own,"own"),("operator()","bound","b"))
    checked(early(emptyOwner,None)==("!",("own.operator bool",)),"empty anchor")
    expect(seed,("operator=","range",("operator*","own")))
    for step,name,which,adjacent,field,limit in [
        (left,"left","start",("start.previous",),"first",
         ("!",("this.bodyOwners.adjacent",arrow("left","last"),"range.first"))),
        (right,"right","stop",("stop.next",),"last",
         ("!",("this.bodyOwners.adjacent","range.last",arrow("right","first"))))]:
        find,ok,loop=step["inner"]
        expect(init(find,name),("operator()","bound",adjacent))
        expect(ok,(name+".operator bool",))
        test,shift,extend=loop["inner"]
        expect(test["inner"][0],limit)
        checked(test["inner"][1]["kind"]=="BreakStmt","physical gap")
        expect(shift,("operator=",which,adjacent))
        expect(extend,("=","range."+field,arrow(name,field)))
    expect(claim,("=","seen",("stop.blockNumber",)))
    expect(init(read,"source"),((("construct","QStringView","this.markdown"),"sliced"),
           "range.first",("-","range.last","range.first")))
    noBracket=lower(early(inspect,None),{("source.contains","91","default"):"(bracket spelling)"})
    expect(init(parse,"next"),("this.readRepair","start",("source.toString",),("!=","table","nullptr")))
    rank=("start.blockNumber",)
    finish=("stop.blockNumber",)
    expect(init(count,"count"),("-",("+",finish,"1"),rank))
    first=(arrow("next","begin"),)
    rejectResult=lower(early(empty,None),{("next.operator bool",):"decoded",
        ("==","count","1"):"(Nat.eqb count 1)",("sourceLine",first):"stillBroken"})
    expect(init(begin,"fresh"),first)
    sameCount,whenMatched=same["inner"]
    expect(sameCount,("==","count",(arrow("next","blockCount"),)))
    yes,peer,iterate,abort=whenMatched["inner"]
    expect(init(yes,"same"),True)
    expect(init(peer,"newBlock"),"fresh")
    start,_,ok,step,loop=iterate["inner"]
    expect(init(start,"old"),"start")
    expect(ok,("old.isValid",))
    expect(step,(",",("operator=","old",("old.next",)),("operator=","newBlock",("newBlock.next",))))
    retain,difference,stop=loop["inner"]
    expect(retain["inner"][0],("&&",("&&",("!",("sourceLine","old")),("!",("sourceLine","newBlock"))),
                               ("!",("retainReferenceFormat","old","start","newBlock"))))
    expect(retain["inner"][1],("=","same",False))
    expect(difference["inner"][0],("||",("||",("!=",("sourceLine","old"),("sourceLine","newBlock")),
          ("operator!=",("old.text",),("newBlock.text",))),("!",("sameInlineContent","old","newBlock","this.page.pureMarkdown"))))
    expect(difference["inner"][1],("=","same",False))
    expect(stop["inner"][0],("operator==","old","stop"))
    checked(stop["inner"][1]["kind"]=="BreakStmt" and early(abort,None)=="same","end owner and no-op")
    expect(log,("rows.append",("fields",rank,"count",(arrow("next","blockCount"),))))
    write=expr(store)
    checked(write[0]=="updates.append" and write[1][:4]==("fields",rank,finish,("move","next")) and
            all(x=="fieldDefault" or x[0]=="defaultValue" for x in write[1][4:]),
            "each replacement has precisely the recorded first and last ranks")
    return f"""
Fixpoint bracket (s:Text) :=
  match s with []=>false | x::xs=>orb (Nat.eqb x 91) (bracket xs) end.
Definition blockedEdge (valid table inCode isDefinition:bool) := {excludedEdge}.
Definition neighborEdge (valid table inCode isDefinition bound begins ends fenced:bool)
      (listGap:bool) past start := andb (negb (orb {excludedEdge} {rejectLine}))
        (orb (Nat.eqb (S past) start) listGap).
Definition groupAllowed (covered isDefinition inCode table bound begins ends fenced:bool)
  spelling (decoded:bool) count blocks (stillBroken rolesEqual equalText equalStyle:bool) :=
  if {excluded} then false
  else if (if table then {rejectCell} else {rejectLine}) then false
  else if {noBracket} then false
  else if {rejectResult} then false
  else negb (andb (Nat.eqb count blocks) (andb (andb rolesEqual equalText) equalStyle)).
(* The original one-to-one entry is a specialization. Its single observed
   unit is one block on either side, so successful restoration has no E. *)
Definition admissible (isDefinition inCode table bound begins ends fenced:bool)
  spelling (decoded:bool) blocks (stillBroken wasBroken equalText equalStyle:bool) :=
  if orb isDefinition inCode then false
  else if (if table then {rejectCell} else {rejectLine}) then false
  else if {noBracket} then false
  else if orb (orb (negb decoded) (negb (Nat.eqb blocks 1))) stillBroken then false
  else negb (andb (andb (negb wasBroken) equalText) equalStyle).
"""


def flow(m):
    (doc,def_,declared,updates,rows,seen,visit,neighbours,left,right,zero,shift,fold,mirror,loop,
     current,endRow,start,stop,retained,style,initial,cursor,first,last,begin,cut,block,marker,
     end,remove,reindex,gutter,layout,invalidate,bind,context)=m
    expect(init(doc,"doc"),("this.page.document",))
    expect(init(def_,"def"),("definition.blockNumber",))
    expect(init(updates,"updates"),("defaultValue","QVector<SectionReplacement>"))
    expect(init(declared,"declared"),("-",("+",("final.blockNumber",),"1"),"def"))
    expect(init(rows,"rows"),("defaultValue","QVector<UndoHistory::ProjectionSpan>"))
    expect(init(seen,"seen"),("-","1"))
    rules=candidates(visit)
    checked(bindings(neighbours)==[("prior",("definition.previous",)),("following",("final.next",))],
            "observe real neighbours before reflow")
    chooseLeft=lower(expr(init(left,"left")),{("prior.isValid",):"priorValid",cell("prior"):"priorCell"})
    chooseRight=lower(expr(init(right,"right")),{"left":"useLeft", ("following.isValid",):"nextValid",
                                                  cell("following"):"nextCell"})
    bitL=("construct","int","left")
    bitR=("construct","int","right")
    either=("||","left","right")
    expect(init(zero,"shift"),"0")
    expect(shift["inner"][1]["inner"][0]["inner"][-1],("as_const","rows"))
    test,amount=shift["inner"][-1]["inner"]
    expect(test,("<","dep.first","def"))
    expect(amount,("+=","shift",("-","dep.after","dep.before")))
    expect(fold,("this.page.history.foldDefinition",("-","def",bitL),
          ("+","declared",("construct","int",either)),"rows"))
    expect(init(mirror,"visible"),"this.bodyBaseline.visible.text")
    firstIt,_,test,step,body=loop["inner"]
    expect(init(firstIt,"it"),("updates.crbegin",))
    expect(test,("operator!=","it",("updates.crend",)))
    expect(step,("operator++","it"))
    locate,lastBlock,bounds,action,text,notify=body["inner"]
    expect(init(locate,"block"),("doc.findBlockByNumber",arrow("it","start")))
    expect(init(lastBlock,"tail"),("doc.findBlockByNumber",arrow("it","last")))
    checked(bindings(bounds)==[("at",("block.position",)),("removed",("-",("-",("+",
        ("tail.position",),("tail.length",)),"1"),"at"))],"exclude terminator of last row")
    expect(action["inner"][0],("!",("this.page.history.projectClosed",arrow("it","start"),
        ("-",("+",arrow("it","last"),"1"),arrow("it","start")),( (arrow("it","document"),"get"),))))
    expect(action["inner"][1],("this.replaceSection",("operator*","it"),False))
    expect(text,("visible.replace","at","removed",(arrow("it","text"),)))
    chars=(arrow(arrow("it","document"),"characterCount"),)
    expect(notify,("this.page.codeScroll.fences.change","doc","at",("-",chars,"1")))
    expect(init(current,"current"),("doc.findBlockByNumber",("+","def","shift")))
    expect(init(endRow,"end"),("doc.findBlockByNumber",("-",("+",("+","def","shift"),"declared"),"1")))
    pos=("current.position",)
    expect(init(start,"at"),("-",pos,bitL))
    expect(init(stop,"stop"),("+",("-",("+",("end.position",),("end.length",)),"1"),bitR))
    expect(init(retained,"retained"),("if","left",("current.previous",),("end.next",)))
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
    expect(bind,("this.deferBodyExport","visible","default","default"))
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
# Physical groups. The scalar presentation above remains the one-row
# specialization used by existing proofs. Here internal line breaks and
# sparse capture widths are derived from independent old/new block lists.
machine += """
Record Piece := piece { frame:Block; errorRow:bool; sameStructure:bool }.
Record Section := section {
  wasVisited:bool; alreadySeen:bool; isDefinition:bool; isCode:bool; isGrid:bool;
  hasBinding:bool; isFenced:bool; alignedFirst:bool; alignedLast:bool;
  fromUnit:nat; pastUnit:nat;
  oldHead:Piece; oldRest:list Piece;
  wasRead:bool; newHead:Piece; newRest:list Piece;
  sameInlineGroup:bool; separatorUnit:nat
}.
Definition oldGroup g:=oldHead g::oldRest g.
Definition freshGroup g:=newHead g::newRest g.
Definition priorWidth g:=length (oldGroup g).
Definition parsedWidth g:=length (freshGroup g).
Definition spelling source g:=selected source (fromUnit g) (pastUnit g-fromUnit g).
Fixpoint equalRoles (old new:list Piece) :=
  match old,new with
  | [],[]=>true
  | a::xs,b::ys=>andb (if errorRow a then errorRow b else negb (errorRow b)) (equalRoles xs ys)
  | _,_=>false end.
Fixpoint equalBody (old new:list Piece) :=
  match old,new with
  | [],[]=>true
  | a::xs,b::ys=>andb (same (units (frame a)) (units (frame b))) (equalBody xs ys)
  | _,_=>false end.
Fixpoint compatible (old new:list Piece) :=
  match old,new with
  | [],[]=>true
  | a::xs,b::ys=>andb (orb (orb (errorRow a) (errorRow b)) (sameStructure b)) (compatible xs ys)
  | _,_=>false end.
Definition needsUpdate source g :=
  andb (wasVisited g)
  (groupAllowed (alreadySeen g) (isDefinition g) (isCode g) (isGrid g)
     (hasBinding g) (alignedFirst g) (alignedLast g) (isFenced g)
     (spelling source g) (wasRead g) (priorWidth g) (parsedWidth g)
     (errorRow (newHead g)) (equalRoles (oldGroup g) (freshGroup g))
     (equalBody (oldGroup g) (freshGroup g))
     (andb (sameInlineGroup g) (compatible (oldGroup g) (freshGroup g)))).
Definition carry old new :=
  if orb (orb (errorRow old) (errorRow new)) (negb (sameStructure new)) then new else
  let b:=frame new in
  piece (block (units b) (inlineData b) (paragraph (frame old)) (initial b)) false true.
Fixpoint carryAll old new :=
  match old,new with
  | a::xs,b::ys=>carry a b::carryAll xs ys
  | _,_=>new end.
Definition prepared g :=
  if Nat.eqb (priorWidth g) (parsedWidth g)
  then carryAll (oldGroup g) (freshGroup g)
  else freshGroup g.
Definition drawn source g :=
  if needsUpdate source g then prepared g else oldGroup g.
Definition bodyOf p:=units (frame p).
Fixpoint joinRows (xs:list Piece) :=
  match xs with
  | []=>[]
  | p::ps=>bodyOf p++(match ps with []=>[] | _=>LF::joinRows ps end)
  end.
Definition wireBefore g := joinRows (oldGroup g)++[separatorUnit g].
Definition wireAfter source g := joinRows (drawn source g)++[separatorUnit g].
Record SectionJob := sectionJob {
   area:Group; offset:nat; erased:nat; added:Text
}.
Definition pending rank pos g :=
  sectionJob (group rank (priorWidth g) (parsedWidth g)) pos
             (length (joinRows (oldGroup g))) (joinRows (prepared g)).
Fixpoint schedule source rank pos gs :=
  match gs with
  | []=>[]
  | g::rest=>
      let tail:=schedule source (rank+priorWidth g) (pos+length (wireBefore g)) rest in
      if needsUpdate source g then pending rank pos g::tail else tail
  end.
Fixpoint applySections js visible :=
  match js with
  | []=>visible
  | j::tail=>splice (applySections tail visible) (offset j) (erased j) (added j)
  end.
Fixpoint rowsBefore gs :=
  match gs with []=>0 | g::tail=>priorWidth g+rowsBefore tail end.
Fixpoint rowsAfter source gs :=
  match gs with []=>0 | g::tail=>length (drawn source g)+rowsAfter source tail end.
Fixpoint removedBefore first js :=
  match js with
  | []=>0
  | j::tail=>let g:=area j in
    (if Nat.ltb (left g) first then beforeCount g else 0)+removedBefore first tail end.
Fixpoint addedBefore first js :=
  match js with
  | []=>0
  | j::tail=>let g:=area j in
    (if Nat.ltb (left g) first then afterCount g else 0)+addedBefore first tail end.
Definition adjusted first js := (first+addedBefore first js)-removedBefore first js.
Definition groupEvents j :=
  ReplaceBlock (left (area j))::UpdateText (offset j) (erased j) (length (added j))::
       UpdateIndex (offset j) (length (added j))::[].
Fixpoint executeEvents js :=
  match js with []=>[] | j::tail=>executeEvents tail++groupEvents j end.
Definition foldRange first count prior replace js :=
  folded (seed first count prior replace) (map area js).
Definition groupTrace standard edge source def declared prior replace js at_ width :=
  let first:=def-leftWidth edge in
  let count:=declared+leftWidth edge+rightWidth edge in
  let hull:=foldRange first count prior replace js in
  let a:=at_-leftWidth edge in let z:=at_+width+rightWidth edge in
  let b:=retained source standard edge in
  Fold (lo hull) (hi hull-lo hull) (replacementSize count hull)::
  Dependents (map left (retainedGroups hull (map area js)))::
  executeEvents js++
  Remove a z::SetFormat (paragraph b) (initial b)::UpdateText a (z-a) 0::
  UpdateIndex a 0::RefreshGutter::Reflow::Invalidate::Bind::SyncTools::[].
"""
