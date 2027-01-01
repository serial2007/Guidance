"""Refine the move splice order and the acceptance of external drops."""
if __package__:
    from .frames import methods,expect,init,returned,early
    from .viewport import checked,expr,walk,unique
else:
    from frames import methods,expect,init,returned,early
    from viewport import checked,expr,walk,unique


def extract_drop():
    m=methods("editor/dropinput.h","ClipboardInput::Drop",dict(movePlan=4,move=3,deliver=6))
    m.update(methods("editor/clipboardinput.h","ClipboardInput::Delivery",dict(arm=2)))
    m.update(methods("editor/droppayload.h","ClipboardInput::DropPayload",dict(append=3,capture=1,matches=1)))
    m.update(methods("editor/droppayload.h","ClipboardInput::DropPayload::Mark",{"operator==":1}))
    return lower(m)


def lower(m):
    deny,delta,issue=m["movePlan"]
    checked(early(deny,("defaultValue","std::optional<InputMethod::Plan>"))==
           ("||",("!",("outside","first","past","target")),(">","target","size")),"outside origin only")
    expect(init(delta,"offset"),("-","target",("if",("<","target","first"),"first","past")))
    returned(issue,("resolve","size","first","past","offset","0",("-","past","first"),"0"))
    doc,guard,size,points,plan,miss,value,empty,prior,valid,grant,begin,insert,received,complete,verify,end,done=m["move"]
    expect(init(doc,"doc"),("source.document",))
    checked(early(guard,False)==("||",("||",("||",("!","doc"),("!=",("destination.document",),"doc")),
           ("!",("source.hasSelection",))),("destination.hasSelection",)),"same document and real selection")
    n=("-",("doc.characterCount",),"1")
    expect(init(size,"size"),n)
    checked([expr(x["inner"][0]) for x in points["inner"]]==[("source.selectionStart",),
            ("source.selectionEnd",),("destination.position",)],"original cut coordinates")
    expect(init(plan,"plan"),("movePlan","size","first","past","target"))
    checked(early(miss,False)==("!",("plan.operator bool",)),"legal move")
    expect(init(value,"value"),"source")
    checked(early(empty,False)==("value.isEmpty",),"reject empty fragment")
    expect(init(prior,"before"),("capture","source"))
    checked(early(valid,False)==("!","before.valid"),"complete pre-insertion observation")
    expect(init(grant,"grant"),("range.bindCommit",("operator*","plan"),("!",("source.hasComplexSelection",))))
    expect(begin,("destination.beginEditBlock",))
    expect(insert,("destination.insertFragment","value"))
    expect(init(received,"received"),("inserted","size",n,"target",("destination.position",)))
    expect(init(complete,"complete"),False)
    expect(verify["inner"][0],"received")
    target,anchor,actual,branch=verify["inner"][1]["inner"]
    expect(init(target,"placed"),"destination")
    expect(anchor,("placed.setPosition","target","KeepAnchor"))
    follows=("follows","first","past","target",("destination.position",),("source.selectionStart",),("source.selectionEnd",))
    expect(actual,("=","complete",("&&",("&&",follows,("before.matches","source")),("before.matches","placed"))))
    check_payload(m)
    checked(list(map(expr,branch["inner"]))==["complete",("source.removeSelectedText",),("placed.removeSelectedText",)],
            "only the acknowledged branch removes the source")
    expect(end,("destination.endEditBlock",))
    returned(done,"complete")
    call=unique(n for n in walk(unique(m["arm"])) if n.get("kind")=="LambdaExpr")
    event=unique(call["inner"][-1]["inner"])
    expect(event["inner"][0],("receipt","point","pos","removed","added"))
    expect(event["inner"][1],("=","this.issued",True))
    ignore,block,_,_,selection,target,reject,local,move,current,internal,doc,count,pos,set_,validate,_,paste,dead,answer=m["deliver"]
    expect(ignore,("event.ignore",))
    checked(early(block,None)==("||",("view.isReadOnly",),("!",("event.mimeData",))),"usable offer")
    expect(init(selection,"selection"),("view.textCursor",))
    expect(init(target,"target"),("view.cursorForPosition",((("event.position",),"toPoint"),)))
    checked(early(reject,None)==("||",("||",("target.isNull",),("!=",("target.document",),("selection.document",))),
            ("target.hasSelection",)),"point destination")
    expect(init(local,"local"),("||",("==",("event.source",),"view"),("==",("event.source",),("view.viewport",))))
    expect(init(move,"moving"),("&&","local",("==",("event.dropAction",),"MoveAction")))
    checked(early(current,None)==("||",("!",("accept","target")),("!",("original.current",))),"current after prompts")
    expect(internal["inner"][0],"moving")
    _,commit,remember,place,accept,stop=internal["inner"][1]["inner"]
    checked(early(commit,None)==("||",("||",("!",("move","selection","target","range")),("!","alive")),
            ("!=",("target.document",),("view.document",))),"move survived")
    expect(remember,("remember","a","b"))
    expect(place,("view.setTextCursor","target"))
    expect(accept,("event.accept",))
    returned(stop,None)
    extent=((("operator->","document"),"characterCount"),)
    expect(init(count,"count"),extent)
    expect(init(pos,"position"),("target.position",))
    expect(set_,("view.setTextCursor","target"))
    stale=("||",("!","alive"),("!",("document.operator bool",)))
    cursor=("view.textCursor",)
    checked(early(validate,None)==("||",("||",("||",("||",stale,("!=","document",("view.document",))),
           ("view.isReadOnly",)),("!=",((cursor,"position"),),"position")),((cursor,"hasSelection"),)),"live unselected drop point")
    expect(paste,("paste",("&","receipt")))
    checked(early(dead,None)==stale,"lifetime after clipboard")
    gate,yes,no=answer["inner"]
    expect(gate,("acknowledge",True,("==","document",("view.document",)),"receipt.issued",(">",extent,"count")))
    expect(unique(yes["inner"]),("event.accept",))
    expect(unique(no["inner"][1]["inner"]),("view.setTextCursor","selection"))
    return program


program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender StringEditor IMEProgram DropKernel.
Definition shift first past point :=
 if Nat.ltb point first then Negative (first-point) else Offset (point-past).
Definition movePlan limit size first past point :=
 if andb (outside first past point) (Nat.leb point size) then
   resolve limit size (range (Offset first) (Offset past)) (shift first past point)
           (Offset 0) (past-first) 0
 else None.
Definition moved old start stop at_ value :=
 let staged:=splice old at_ 0 value in
 let from:=if Nat.ltb at_ start then start+length value else start in
 splice staged from (stop-start) [].
Definition finish old start stop at_ delivered cursor :=
 let staged:=splice old at_ 0 delivered in
 if inserted (length old) (length staged) at_ cursor then
   if Operations.same delivered (selected old start (stop-start)) then
     (true,moved old start stop at_ delivered)
   else (false,splice staged at_ (length delivered) [])
 else (false,staged).
"""

program+="""
(* Formats are the observed QTextFormat values. Use one opaque key per
   equality class, not a hash. Newest run first, so the tail of the
   C++ QList is the head of this accumulator. *)
Record Mark:=mark { beginAt:nat; endAt:nat; format:Text }.
Definition addMark a z value marks :=
 if Nat.leb z a then marks else
 match marks with
 | []=>[mark a z value]
 | h::t=>if andb (Nat.eqb (endAt h) a) (Operations.same (format h) value)
         then mark (beginAt h) z (format h)::t else mark a z value::marks end.
Fixpoint capture (xs:list Mark) acc:=
 match xs with []=>acc|h::t=>capture t (addMark (beginAt h) (endAt h) (format h) acc) end.
Fixpoint sameMarks xs ys :=
 match xs,ys with
 | [],[]=>true
 | a::ls,b::rs=>andb (andb (andb (Nat.eqb (beginAt a) (beginAt b))
          (Nat.eqb (endAt a) (endAt b))) (Operations.same (format a) (format b)))
          (sameMarks ls rs)
 | _,_=>false end.
Record View:=view { valid:bool; raw:Text; observed:list Mark }.
Definition matches a b:=
 andb (andb (andb (valid a) (valid b)) (Operations.same (raw a) (raw b)))
     (sameMarks (capture (observed a) []) (capture (observed b) [])).
Definition complete a z p cursor x y prior current placed :=
 andb (andb (follows a z p cursor x y) (matches prior current)) (matches prior placed).
Definition observedFinish old a z p cursor x y prior current placed :=
 let delivered:=raw placed in
 let staged:=splice old p 0 delivered in
 if inserted (length old) (length staged) p cursor then
  if complete a z p cursor x y prior current placed
  then (true,splice staged x (y-x) [])
  else (false,splice staged p (length delivered) [])
 else (false,staged).
"""


def check_payload(m):
    returned(unique(m["operator=="]),("&&",("&&",("==","this.first","other.first"),
        ("==","this.past","other.past")),("operator==","this.value","other.value")))
    skip,write=m["append"]
    checked(early(skip,None)==("<=","past","first"),"empty fragment")
    cond,merge,add=write["inner"]
    last=("this.marks.last",)
    expect(cond,("&&",("&&",("!",("this.marks.isEmpty",)),("==",(last,"past"),"first")),
                 ("operator==",(last,"value"),"format")))
    expect(merge,("=",(last,"past"),"past"))
    expect(add,("this.marks.append",("fields","first","past","format")))
    _,dead,coords,raw,guard,initial,loop,valid,out=m["capture"]
    checked(early(dead,"result")==("||",("cursor.isNull",),("!",("cursor.hasSelection",))),"selection")
    checked([expr(d["inner"][-1]) for d in coords["inner"]]==[("cursor.selectionStart",),
            ("cursor.selectionEnd",)],"current range")
    width=("-","past","first")
    expect(raw,("operator=","result.raw",("captureUnits",("cursor.document",),"first",width)))
    checked(early(guard,"result")==("!=",("result.raw.size",),width),"complete physical extent")
    expect(init(initial,"covered"),"first")
    start,_,test,step,body=loop["inner"]
    expect(init(start,"block"),((("cursor.document",),"findBlock"),"first"))
    expect(test,("&&",("block.isValid",),("<",("block.position",),"past")))
    expect(step,("operator=","block",("block.next",)))
    frags,end,stop,gate,advance,header,clear,issue,ordinal,grid=body["inner"]
    seed,_,active,inc,run=frags["inner"]
    expect(init(seed,"it"),("block.begin",))
    expect(active,("!",("it.atEnd",)))
    expect(inc,("operator++","it"))
    part,leave,clip,empty,follows,next_,emit=run["inner"]
    expect(init(part,"part"),("it.fragment",))
    expect(leave["inner"][0],(">=",("part.position",),"past"))
    checked([expr(d["inner"][-1]) for d in clip["inner"]]==[("qMax","first",("part.position",)),
             ("qMin","past",("+",("part.position",),("part.length",)))],"half-open overlap")
    expect(empty["inner"][0],(">=","a","z"))
    checked(early(follows,"result")==("!=","a","covered"),"no unobserved unit")
    expect(next_,("=","covered","z"))
    expect(emit,("result.append",("-","a","first"),("-","z","first"),("part.charFormat",)))
    expect(init(end,"end"),("-",("+",("block.position",),("block.length",)),"1"))
    expect(stop["inner"][0],(">=","end","past"))
    checked([x["inner"][1]["kind"] for x in (leave,empty,stop)]==
            ["BreakStmt","ContinueStmt","BreakStmt"],"clipping control")
    checked(early(gate,"result")==("!=","covered","end"),"header at the real edge")
    expect(advance,("++","covered"))
    expect(init(header,"header"),("block.blockFormat",))
    expect(clear,("header.setObjectIndex",("-","1")))
    edge=("-","end","first")
    def boundary(value):
        return ("result.append",edge,("+",edge,"1"),value)
    expect(issue,boundary("header"))
    expect(init(ordinal["inner"][0],"list"),("block.textList",))
    expect(ordinal["inner"][1],"list")
    expect(ordinal["inner"][2],boundary(("list.format",)))
    expect(init(grid["inner"][0],"table"),((("construct","QTextCursor","block"),"currentTable"),))
    expect(grid["inner"][1],"table")
    slot,current,cell,reset,emit=grid["inner"][2]["inner"]
    expect(init(slot,"slot"),("table.cellAt",("block.position",)))
    checked(early(current,"result")==("!",("slot.isValid",)),"live table cell")
    expect(init(cell,"cell"),("slot.format",))
    expect(reset,("cell.setObjectIndex",("-","1")))
    expect(emit,boundary("cell"))
    expect(valid,("=","result.valid",("==","covered","past")))
    returned(out,"result")
    read,match=m["matches"]
    expect(init(read,"actual"),("capture","cursor"))
    returned(match,("&&",("&&",("&&","this.valid","actual.valid"),
           ("operator==","this.raw","actual.raw")),("operator==","this.marks","actual.marks")))


program+="""
(* Active nonempty intersections in cursor order. At a block edge also
   store its list and cell formats at the same one-unit location. *)
Record Coverage:=interval { low:nat; high:nat; primary:Text; extras:list Text }.
Definition emit lo c:=map (fun v=>mark (low c-lo) (high c-lo) v) (primary c::extras c).
Fixpoint collect lo covered past xs :option (list Mark):=
 match xs with
 | []=>if Nat.eqb covered past then Some [] else None
 | h::t=>if andb (Nat.eqb (low h) covered) (Nat.ltb (low h) (high h))
   then option_map (fun ms=>emit lo h++ms) (collect lo (high h) past t)
   else None end.
Definition checkedSelection lo z units coverage :=
 match collect lo lo z coverage with
 | Some ms=>view (Nat.eqb (length units) (z-lo)) units ms
 | None=>view false units [] end.
"""
