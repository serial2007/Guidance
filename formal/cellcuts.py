"""Lower the rectangular iterators, detached snapshots and cursor state.
A Qt cellAt result is an observation. Neither equality of neighbouring
payloads nor the width of one signal determines the selected occurrences."""
if __package__:
    from .frames import methods,init,expect,early,returned,checked,expr,strip,arrow,unique
else:
    from frames import methods,init,expect,early,returned,checked,expr,strip,arrow,unique


def extract_cell_cuts():
    m=methods('document/logicalselection.h','Logical::Selection',dict(Selection=1,cellCuts=0,project=1,columnBreak=1,current=1,visit=1))
    m.update(methods("document/logicalselection.h","Logical::Selection::Rectangle",dict(contains=1)))
    m.update(methods("editor/undohistory.h","UndoHistory::SelectionScope",dict(SelectionScope=2)))
    m.update(methods('editor/cellcuts.h','EditHistory::CellCuts',dict(erase=1,observe=6)))
    m.update(methods('editor/undohistory.h','UndoHistory',dict(recordInput=5,record=3,step=2,expectReplacement=1,setUndoSelection=3)))
    m.update(methods('editor/writingpage.h','WritingPage',dict(clearCellSelection=1,removeTablePart=1)))
    m['copyGrid']=methods("document/documentcopy.cpp","Markdown::(anonymous namespace)::DocumentCopy",dict(grid=2))['grid']
    return lower(m)


def fields(node):
    return [(x["name"],expr(x["inner"][-1])) for x in node["inner"]]


def skip(stmt,cond):
    expect(stmt["inner"][0],cond)
    checked(stmt["inner"][1]["kind"]=="ContinueStmt","skip this occurrence")


def rectangular(m):
    s=m["Selection"]
    checked(early(s[0],None)==("cursor.isNull",),"null cursor")
    expect(s[1],("operator=","this.doc",("cursor.document",)))
    expect(s[2],("=","this.revision",(arrow("this.doc","revision"),)))
    expect(s[3],("operator=","this.points",("fields",("cursor.anchor",),("cursor.position",))))
    expect(s[4]["inner"][0],("cursor.hasComplexSelection",))
    _,get,table,guard,save=s[4]["inner"][1]["inner"]
    expect(get,("cursor.selectedTableCells",("&","row"),("&","rows"),("&","col"),("&","cols")))
    expect(init(table,"table"),("cursor.currentTable",))
    expect(guard["inner"][0],("||",("||",("!","table"),("!",("axis","row","rows",("table.rows",)))),
           ("!",("axis","col","cols",("table.columns",)))))
    clear,stop=guard["inner"][1]["inner"]
    expect(clear,("this.doc.clear",))
    returned(stop,None)
    expect(save,("operator=","this.cells",("fields","table",("fields","row",("+","row","rows")),
           ("fields","col",("+","col","cols")))))
    extent=("-", (arrow("this.doc","characterCount"),),"1")
    returned(m["current"][0],("&&",("&&",("&&",("&&",("this.doc.operator bool",),
        ("operator==","this.doc","document")),("==","this.revision",(arrow("this.doc","revision"),))),
        ("this.points.valid",extent)),("||",("!","this.cells.rows.end"),("!",("this.cells.table.isNull",)))))
    returned(m["contains"][0],("&&",("cell.isValid",),("owns",("cell.row",),("cell.column",),
             "this.rows.first","this.rows.end","this.columns.first","this.columns.end")))
    cellAt=arrow("this.cells.table","cellAt")
    p=m["project"]
    expect(p[2]["inner"][0],("!",("this.cells.contains",(cellAt,("block.position",)))))
    returned(p[3],("fields",("fields",("block.position",),("-",("+",("block.position",),("block.length",)),"1")),True))
    stop,cell,ret=m["columnBreak"]
    checked(early(stop,False)==("||",("!",("this.rectangular",)),("!",("this.current",("block.document",)))),
            "columns only for a live rectangle")
    expect(init(cell,"cell"),(cellAt,("block.position",)))
    returned(ret,("&&",("&&",("this.cells.contains","cell"),("operator==",((("cell.lastCursorPosition",),"block"),),"block")),
                  ("<",("+",("cell.column",),("cell.columnSpan",)),"this.cells.columns.end")))
    def loop(node):
        for name,axis in (("row","rows"),("col","columns")):
            start,_,cond,step,node=node["inner"]
            expect(init(start,name),"this.cells."+axis+".first")
            expect(cond,("<",name,"this.cells."+axis+".end"))
            expect(step,("++",name))
        cell,*rest=node["inner"]
        expect(init(cell,"cell"),(cellAt,"row","col"))
        return rest
    alias=("||",("!=",("cell.row",),"row"),("!=",("cell.column",),"col"))
    ignore,walk=loop(m["visit"][-1])
    skip(ignore,alias)
    start,_,cond,step,visit=walk["inner"]
    expect(init(start,"b"),((("cell.firstCursorPosition",),"block"),))
    expect(cond,("&&",("b.isValid",),("<=",("b.position",),("cell.lastPosition",))))
    expect(step,("operator=","b",("b.next",)))
    expect(visit,("visitBlock","b",("this.project","b")))
    _,deny,prior,walk,done=m["cellCuts"]
    checked(early(deny,"result")==("||",("!",("this.rectangular",)),
         ("!",("this.current",("this.doc.operator const QTextDocument *",)))),"snapshot gate")
    expect(init(prior,"previous"),"0")
    bad,ignore,span,empty,guard,add,advance=loop(walk)
    reject=("defaultValue","QList<Span>")
    checked(early(bad,reject)==("!",("cell.isValid",)),"reject missing cells")
    skip(ignore,alias)
    checked(fields(span)==[("first",("cell.firstPosition",)),("past",("cell.lastPosition",))],"frame cuts")
    skip(empty,("==","first","past"))
    checked(early(guard,reject)==("!",("interval","previous","first","past",extent)),"ordered cuts")
    expect(add,("result.append",("fields","first","past")))
    expect(advance,("=","previous","past"))
    returned(done,"result")
    grid=m["copyGrid"]
    expect(init(grid[0],"table"),("cursor.insertTable",("source.rows",),("source.columns",),("source.format",)))
    cell,skip_,merge,target,style,a,b,put,copy=grid[2]["inner"][-1]["inner"][0]["inner"][-1]["inner"]
    expect(init(cell,"cell"),("source.cellAt","r","col"))
    skip(skip_,("||",("!=",("cell.row",),"r"),alias[2]))
    expect(merge["inner"][0],("spanning",("cell.rowSpan",),("cell.columnSpan",)))
    expect(merge["inner"][1],("table.mergeCells","r","col",("cell.rowSpan",),("cell.columnSpan",)))
    expect(init(target,"target"),("table.cellAt","r","col"))
    expect(init(style,"style"),("cell.format",))
    expect(a,("style.clearProperty","TableCellRowSpan"))
    expect(b,("style.clearProperty","TableCellColumnSpan"))
    expect(put,("target.setFormat","style"))
    expect(copy,("this.contents",("target.firstCursorPosition",),("cell.begin",),("cell.end",),"default"))


def observe(m):
    e,loop=m["erase"]
    expect(init(e,"edit"),"document")
    start,_,cond,advance,body=loop["inner"]
    expect(init(start,"it"),("this.cuts.crbegin",))
    expect(cond,("operator!=","it",("this.cuts.crend",)))
    expect(advance,("operator++","it"))
    a,b,c=body["inner"]
    expect(a,("edit.setPosition",arrow("it","first"),"default"))
    expect(b,("edit.setPosition",arrow("it","end"),"KeepAnchor"))
    expect(c,("edit.removeSelectedText",))
    guard,ends,_,starts,same,loop,tail,ok=m["observe"]
    deny=("defaultValue","QList<TextDiff::Change>")
    checked(early(guard,deny)==("||",("||",("||",("!","before"),("!","after")),
            ("!=",("-",("before.characterCount",),"1"),"length")),
            ("!",("editableExtent","length",("-",("after.characterCount",),"1"),"pos","removed","added"))),
            "notice extent")
    checked(fields(ends)==[("oldEnd",("+","pos","removed")),("newEnd",("+","pos","added"))] and
            fields(starts)==[("x","pos"),("y","pos")],"notice coordinates")
    check,empty,old,end=init(same,"same")["inner"][-1]["inner"]
    checked(early(check,False)==(">","n",("-","newEnd","y")) and early(empty,True)==("!","n"),"available span")
    expect(init(old,"old"),("captureUnits","before","x","n"))
    returned(end,("&&",("==",("old.size",),"n"),("operator==","old",("captureUnits","after","y","n"))))
    expect(loop["inner"][1]["inner"][0]["inner"][-1],"this.cuts")
    order,n,agree,step,issue,next_=loop["inner"][-1]["inner"]
    checked(early(order,deny)==("!",("interval","x","cut.first","cut.end","oldEnd")),"forward cut")
    expect(init(n,"kept"),("-","cut.first","x"))
    checked(early(agree,deny)==("!",("operator()","same","kept")),"unchanged island")
    expect(step,("+=","y","kept"))
    expect(issue,("result.append",("fields","y",("-","cut.end","cut.first"),"y","0")))
    expect(next_,("=","x","cut.end"))
    checked(early(tail,deny)==("||",("!=",("-","oldEnd","x"),("-","newEnd","y")),
            ("!",("operator()","same",("-","oldEnd","x")))),"finish both tapes")
    returned(ok,"result")
    enabled,scope=m["recordInput"][5]["inner"]
    expect(enabled,("&&",("&&","this.cellCuts","authored"),("!",("range.bound",))))
    plan,read,apply=scope["inner"]
    expect(init(plan,"plan"),("exchange","this.cellCuts","nullptr"))
    expect(init(read,"changes"),("plan.observe",("this.mirror.get",),("this.doc.operator QTextDocument *",),
                                 ("runs.covered",),"pos","removed","added"))
    expect(apply["inner"][0],("!",("changes.isEmpty",)))
    run,first,save,publish,_=apply["inner"][1]["inner"]
    expect(run["inner"][-1],("base.runs.replace","cut.before","cut.removed",("rect",)))
    expect(init(first,"first"),("changes.takeFirst",))
    expect(save,("operator=","this.beforeInput",("fields","this.inputEpoch","runs","first",
           ("defaultValue","std::optional<InputBasis>"),"changes")))
    announce,extra=publish["inner"][1]["inner"]
    expect(announce,("operator()","this.inputRecorded","first"))
    expect(extra["inner"][-1],("operator()","this.inputRecorded","cut"))
    g=m["clearCellSelection"]
    checked(early(g[0],False)==("||",("||",("!",("c.hasComplexSelection",)),("this.isReadOnly",)),
          ("!=",("c.document",),("this.document",))),"live complex edit")
    expect(init(g[1],"plan"),"c")
    checked(early(g[2],True)==("plan.cuts.isEmpty",),"empty handled without mutation")
    expect(init(g[5],"granted"),("this.history.expectClear","plan"))
    for node,call in zip(g[6:13],[("c.clearSelection",),("c.beginEditBlock",),("plan.erase",("this.document",)),
            ("c.endEditBlock",),("this.history.setUndoSelection","anchor","focus","default"),
            ("c.setPosition",(("plan.cuts.first",),"first"),"default"),("this.setTextCursor","c")],strict=True):
        expect(node,call)


def direction(m):
    guard,owner,save,snap=m["SelectionScope"]
    checked(early(guard,None)==("||",("||",("||",("!","history"),("cursor.isNull",)),
             ("operator!=",("cursor.document",),"history.doc")),("operator==","history.intended.document","history.doc")),
             "only outer live cursor may set the selection")
    expect(owner,("operator=","this.owner","history"))
    expect(save,("operator=","this.previous","history.intended"))
    expect(snap,("operator=","history.intended",("fields",("cursor.document",),("cursor.anchor",),
                 ("cursor.position",),"history.issued")))
    valid,ret=m["expectReplacement"]
    expect(init(valid,"valid"),("&&",("!",("range.isNull",)),("operator==",("range.document",),"this.doc")))
    test,yes,no=expr(ret["inner"][0])[2][1:]
    checked(test=="valid" and yes==("construct","Typing",("fields",("if",("range.hasComplexSelection",),
            ("-","1"),("range.selectionStart",)),("-",("range.selectionEnd",),("range.selectionStart",)),
            True,("range.anchor",),("range.position",))),"typing preserves both endpoints")
    add,attach,reset,clear=m["record"][21]["inner"][1]["inner"]
    save,choose,*rest=add["inner"][1]["inner"]
    checked(expr(save["inner"][1]["inner"][1])[1][7:9]==("pos","pos"),"source notification fallback")
    expect(save["inner"][2]["inner"][0],("this.past.append",("capture",("this.mirror.get",),"block","pos","pos",
             "oldCount","newCount","closed")))
    def endpoints(body,a,p):
        expect(body["inner"][0],("=", (("this.past.last",),"anchor"),a))
        expect(body["inner"][1],("=", (("this.past.last",),"position"),p))
    scoped,primary,fallback=choose["inner"]
    expect(scoped,("operator==","this.intended.document","this.doc"))
    endpoints(primary,"this.intended.anchor","this.intended.focus")
    expect(fallback["inner"][0],("&&","this.typing.replacement",("||",("<","this.typing.first","0"),
        ("&&",("<=","pos","this.typing.first"),(">=",("+","pos","removed"),("+","this.typing.first","this.typing.erased"))))))
    endpoints(fallback["inner"][1],"this.typing.anchor","this.typing.focus")
    expect(rest[-3],("++","this.issued"))
    expect(clear,("this.future.clear",))
    guard,write=m["setUndoSelection"][0]["inner"]
    expect(guard,("&&",("!",("this.past.isEmpty",)),("||",("operator!=","this.intended.document","this.doc"),
                ("!=","this.intended.initial","this.issued"))))
    endpoints(write,"anchor","pos")


def lower(m):
    rectangular(m)
    observe(m)
    direction(m)
    return program


program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender IndexedRows GridCommandProgram.
Require CellSelectionKernel ScopeProgram.
Definition Point:Type:=(nat*nat)%type.
Definition Cut:Type:=(nat*nat)%type.
Record Cell := cell {
 home:Point; high:nat; wide:nat; beginCell:nat; endCell:nat; style:nat; payload:Text
}.
Definition owned b c:=CellSelectionKernel.owns (fst (home c)) (snd (home c))
 (top b) (top b+height b) (left b) (left b+width b).
Definition columnTab b c last:=andb (andb (owned b c) last)
 (Nat.ltb (snd (home c)+wide c) (left b+width b)).
Fixpoint axisFrom start count:list nat:=
 match count with 0=>[]| S k=>start::axisFrom (S start) k end.
Definition fieldsIn b:=flat_map (fun r=>map (fun j=>(r,j)) (axisFrom (left b) (width b)))
 (axisFrom (top b) (height b)).
Definition anchorAt (p:Point) c:=
 andb (Nat.eqb (fst (home c)) (fst p)) (Nat.eqb (snd (home c)) (snd p)).
Definition visit (read:Point->option Cell) p:=
 match read p with Some c=>if anchorAt p c then [c] else []|None=>[] end.
Definition cloned c:=
 let span:=if ScopeProgram.spanning (high c) (wide c) then (high c,wide c) else (1,1) in
 cell (home c) (fst span) (snd span) (beginCell c) (endCell c) (style c) (payload c).
Definition appendCut (cut:Cut) tail:=match tail with
 |Some more=>Some (cut::more)|None=>None end.
Fixpoint collect (read:Point->option Cell) ps prior stop:option (list Cut):=
 match ps with []=>Some [] |p::t=>
 match read p with None=>None|Some c=>
 let a:=beginCell c in let b:=endCell c in
 if andb (anchorAt p c) (negb (Nat.eqb a b)) then
  if CellSelectionKernel.interval prior a b stop
  then appendCut (a,b) (collect read t b stop) else None
 else collect read t prior stop end end.
Definition live (present sameDoc sameRevision valid complex table:bool):=
 andb (andb (andb (andb present sameDoc) sameRevision) valid) (orb (negb complex) table).
Definition selectedCuts ready R C bounds read limit:=
 if andb ready (validGrid R C bounds) then
 match collect read (fieldsIn bounds) 0 limit with Some cs=>cs|None=>[] end else [].
Fixpoint erase (cs:list Cut) (doc:Text):Text:=
 match cs with []=>doc | (a,b)::rest=>splice (erase rest doc) a (b-a) [] end.
(* old and new are the unread suffixes of the reported ranges only.
   x and y are absolute UTF-16 offsets, oldEnd=x+length old. *)
Fixpoint observe (cs:list Cut) x y (old new:Text):option (list Cut):=
 match cs with
 | []=>if sameText old new then Some [] else None
 | (a,b)::rest=>
   if CellSelectionKernel.interval x a b (x+length old) then
     let n:=a-x in let j:=y+n in
     if Nat.leb n (length new) then
       if sameText (firstn n old) (firstn n new)
       then appendCut (j,b-a) (observe rest b j (skipn (b-x) old) (skipn n new))
       else None else None else None end.
Fixpoint issue (changes:list Cut) (doc:Text):Text:=
 match changes with []=>doc | (j,n)::rest=>issue rest (splice doc j n []) end.
Definition admit (pending authored bound:bool) cuts start before after:=
 if andb (andb pending authored) (negb bound) then
 match observe cuts start start before after with Some (h::t)=>Some (h,t)|_=>None end
 else None.
Definition capture (intent:option Point) (replacement complex:bool) first width (typing:Point) pos removed:=
 match intent with Some p=>p |None=>
 if andb replacement (orb complex (andb (Nat.leb pos first) (Nat.leb (first+width) (pos+removed))))
 then typing else (pos,pos) end.
Definition overridePoint (scoped:bool) initial issued (requested saved:Point):=
 if orb (negb scoped) (negb (Nat.eqb initial issued)) then requested else saved.
"""
