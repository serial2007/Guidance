"""Lower the local, non-list branch of UndoHistory::State.

The interpreter exposes the UTF-16 cursor cuts and the two independent
format writes at the first block. The fragment is computed from those
cuts. It is never an extra argument containing the desired restoration.
"""
if __package__:
    from .frames import methods, expect, init, returned, early
    from .viewport import expr, checked, lower, unique, walk, strip
else:
    from frames import methods, expect, init, returned, early
    from viewport import expr, checked, lower, unique, walk, strip


def extract_fragment():
    state=methods("editor/undohistory.h","UndoHistory::State",
                  {"capture":7,"range":3,"restore":1,"fragment":0,"ownsInitial":1})
    history=methods("editor/undohistory.h","UndoHistory",{"step":2})
    leading=methods("document/markdown.h","Markdown::LeadingList",{"capture":1,"restore":1})
    editor=methods("editor/editor.h","Editor",{"Editor":0})
    return fragment(state,history,leading)+callback_program(hook_method(editor),history)


def arithmetic(e, leaves):
    if e in leaves:
        return leaves[e]
    op,x,y=e
    checked(op in ("+","-"),"cursor calculation")
    return "("+arithmetic(x,leaves)+op+arithmetic(y,leaves)+")"


def range_program(state):
    start,kind,result=state["range"]
    expect(init(start,"c"),"doc")
    whole,select,local=kind["inner"]
    expect(whole,("<","block","0"))
    expect(select,("c.select","Document"))
    begin,end,position=local["inner"]
    expect(begin,("operator=","c",("construct","QTextCursor",("doc.findBlockByNumber","block"))))
    name,index=expr(init(end,"last"))
    checked(name=="doc.findBlockByNumber","last block rank")
    call,limit,mode=expr(position)
    checked((call,mode)==("c.setPosition","KeepAnchor"),"forward range")
    returned(result,"c")
    rank=arithmetic(index,{"block":"b","count":"n","1":"1"})
    finish=arithmetic(limit,{("last.position",):"(blockPosition doc last)",
                             ("last.length",):"(blockLength lastRow)","1":"1"})
    return f"""
Definition lastIndex (b n:nat):={rank}.
Definition nativeRange (doc:Blocks) b n :=
 let last:=lastIndex b n in
 match readBlock doc b,readBlock doc last with
 | Some firstRow,Some lastRow=>
    Some (firstRow,blockPosition doc b,{finish})
 | _,_=>None end.
"""


def capture_program(state,leading):
    observe,window,head,items,save,size,done=state["capture"]
    expect(observe["inner"][1],("++","current.fullFragments"))
    expect(init(window,"c"),("range","doc","block","count"))
    expect(init(head,"first"),("doc.findBlock",("c.selectionStart",)))
    expect(items["inner"][0],("&&",(">=","block","0"),("||","closed",("first.currentList",))))
    fields=expr(init(save,"result"))
    checked(fields[0]=="fields" and fields[4]==("construct","QTextDocumentFragment","c")
            and fields[9]==("capture",("first.block",)),"fragment data and leading list")
    positions={"block":"b","count":"n","replaceCount":"m","anchor":"anchor","pos":"pos"}
    names=[positions[fields[i]] for i in (1,2,3,7,8)]
    meta={("first.blockFormat",):"(paragraph firstRow)",
          ("first.blockCharFormat",):"(initial firstRow)"}
    setter,field,units=expr(size)
    checked((setter,field)==("=","result.fragmentUnits"),"saved unit count")
    count=arithmetic(units,{("c.selectionStart",):"a",("c.selectionEnd",):"z"})
    returned(done,"result")
    # An unlisted first block cannot acquire a list from the view.
    expect(init(leading["capture"][0],"list"),("first.textList",))
    expect(leading["capture"][1]["inner"][0],("||",("!","list"),("!=",("first.length",),"1")))
    checked(early(leading["restore"][0],None)==("||",("==",("this.format.style",),"ListStyleUndefined"),
            ((("doc.begin",),"textList"),)),"absent leading list is inert")
    return f"""
Definition nativeCapture doc b anchor pos n m :=
 match nativeRange doc b n with
 | None=>None
 | Some (firstRow,a,z)=>
    Some (snapshot {' '.join(names)} {meta[fields[5]]} {meta[fields[6]]}
                   (fragmentCells (tape doc) a z) {count})
 end.
"""


def restore_program(state):
    geometry,window,index,begin,erase,branches,literal,end=state["restore"]
    expect(geometry["inner"][0],("this.geometry.operator bool",))
    call,document,rank,width=expr(init(window,"c"))
    checked((call,document)==("range","doc"),"erase a block window")
    offset={"this.block":"(firstRank s)","this.replaceCount":"(consume s)","this.count":"(storedCount s)"}
    expect(init(index,"index"),((("c.blockFormat",),"objectIndex"),))
    expect(begin,("c.beginEditBlock",))
    expect(erase,("c.removeSelectedText",))
    expect(branches["inner"][0],("!",("this.items.isEmpty",)))
    reset,saved,write,first,fmt,owner,apply,lists,initial=branches["inner"][2]["inner"]
    expect(reset["inner"][0],("&&",("<","this.block","0"),("c.currentList",)))
    expect(init(saved,"saved"),("this.fragment",))
    checked(early(state["fragment"][0],"this.content")==("!",("this.parkedFragment.operator bool",)),
            "unparked text is the captured fragment")
    emit=lower(expr(write["inner"][0]),{("saved.isEmpty",):"(fragmentEmpty data)"})
    expect(write["inner"][1],("c.insertFragment","saved"))
    expect(init(first,"first"),("if",("<","this.block","0"),("doc.begin",),
                                 ("doc.findBlockByNumber","this.block")))
    expect(init(fmt,"bf"),"this.format")
    expect(owner,("bf.setObjectIndex",((("first.blockFormat",),"objectIndex"),)))
    expect(apply,("first.setBlockFormat","bf"))
    expect(lists,("this.leadingList.restore","doc"))
    table,root,cell,test=state["ownsInitial"]
    expect(init(table,"table"),("first.currentTable",))
    checked(early(root,True)==("!","table"),"root paragraph owns its initial face")
    expect(init(cell,"cell"),("table.cellAt",("first.position",)))
    inside=lower(expr(unique(test["inner"])),{("cell.isValid",):"valid",
        ("<",("cell.firstPosition",),("first.position",)):"(Nat.ltb opening position)"})
    expect(initial["inner"][0],("ownsInitial","first"))
    apply_initial="(negb preserveMarker)"
    expect(initial["inner"][1],("first.setBlockCharFormat","this.initial"))
    expect(end,("c.endEditBlock",))
    program=f"""
Definition ownsInitial (inTable valid:bool) opening position :=
 if inTable then {inside} else true.
Definition nativeRestore (doc:Blocks) s (preserveMarker:bool) :=
 match nativeRange doc {offset[rank]} {offset[width]} with
 | None=>None
 | Some (head,a,z)=>
   let data:=savedCells s in
   let payload:=if {emit} then data else [] in
   let face:=if {apply_initial} then savedInitial s else initial head in
   Some (firstn a (tape doc) ++ Header (savedParagraph s) face ::
         payload ++ skipn (S z) (tape doc))
 end.
"""
    cond,body=literal["inner"]
    gate=lower(expr(cond),{(">=","this.literalStart","0"):"present",
                           (">","this.position","this.literalStart"):"(Nat.ltb left right)",
                           ("<","this.position",("doc.characterCount",)):"(Nat.ltb right total)"})
    mark,tag,lambda_,choose=body["inner"]
    expect(init(mark,"literal"),("defaultValue","QTextCharFormat"))
    expect(tag,("literal.setProperty","Escaped",True))
    fn=init(lambda_,"escape")["inner"][-1]["inner"]
    checked([expr(x) for x in fn]==[("c.setPosition","from","default"),
        ("c.setPosition","to","KeepAnchor"),("c.mergeCharFormat","literal")],"only merge Escaped")
    pick,both,one=choose["inner"]
    expect(pick,"this.delimiterWidth")
    def bounds(node):
        op,call,a,b=expr(node)
        checked((op,call)==("operator()","escape"),"apply delimiter")
        inputs={"this.literalStart":"left","this.position":"right","this.delimiterWidth":"width"}
        return "("+arithmetic(a,inputs)+","+arithmetic(b,inputs)+")"
    first,last=both["inner"]
    return program+f"""
Definition restoreCell doc s valid opening :=
 nativeRestore doc s (negb (ownsInitial true valid opening (blockPosition doc (firstRank s)))).
Definition marks (present:bool) left right width total : list (nat*nat) :=
 if {gate} then
   if Nat.eqb width 0 then [{bounds(unique(one['inner']))}]
   else {bounds(first)}::{bounds(last)}::[]
 else [].
"""


def transfer_program(history):
    step=history["step"]
    prepare=unique(n for n in walk(step[16]) if n.get("kind")=="LambdaExpr")["inner"][-1]["inner"]
    test,_,plain=prepare[2]["inner"]
    expect(test,("target.geometry.operator bool",))
    op,dest,invoke=expr(unique(plain["inner"]))
    checked((op,dest,invoke[:2])==("=","inverse",("capture","this.doc")) and invoke[-1]=="target.closed",
            "capture inverse before restoring")
    args={"target.block":"(firstRank s)","target.replaceCount":"(consume s)","target.count":"(storedCount s)",
          ("cursor.anchor",):"anchor",("cursor.position",):"pos"}
    capture=" ".join(args[x] for x in invoke[2:-1])
    expect(prepare[-10],("=","inverse.requiredStop","target.restoredStop"))
    expect(prepare[-9],("=","inverse.restoredStop","target.requiredStop"))
    expect(prepare[-5],("operator=","inverse.origins","this.origins"))
    expect(prepare[-3],("operator=","inverse.serialized","this.serialized"))
    expect(step[22],("operator=","this.serialized","state.serialized"))
    expect(step[25],("=","this.activeStop","state.restoredStop"))
    expect(step[26],("operator=","this.origins","state.origins"))
    restore=init(step[28],"restore")["inner"][-1]["inner"]
    expect(restore[5],("part.restore",("this.doc.operator QTextDocument *",)))
    expect(step[34]["inner"][-2],("restore","state"))
    expect(step[39]["inner"][0],("state.geometry.operator bool",))
    expect(unique(step[39]["inner"][-1]["inner"]),("c.setPosition",("qBound","0",
           ("qMin","state.anchor","state.position"),"last"),"default"))
    expect(step[40],("edit.setTextCursor","c"))
    return f"""
Definition nativeInverse (doc:Blocks) s anchor pos :=
 nativeCapture doc {capture}.
Definition nativeCaret s total :=
 Nat.min (Nat.min (savedAnchor s) (savedPoint s)) (total-1).
"""


def fragment(state,history,leading):
    return ("""From Corelib Require Import Lists.ListDef.
Require Import EditRender FragmentState Pieces WriteState WriteExec.
"""+range_program(state)+capture_program(state,leading)+restore_program(state)+transfer_program(history))


def hook_method(editor):
    matches=[]
    for assign in editor["Editor"]:
        op=strip(assign)
        if op["kind"]!="CXXOperatorCallExpr" or len(op["inner"])!=3:
            continue
        if op["inner"][1].get("name")=="restored":
            matches.append(assign)
    return unique(matches)


def callback_program(hook,history):
    """Entry conditions and terminal side effects of Editor's restored hook.

    The paired mirror's coordinate update does not install a source root.
    The two QString identity observations are separate from value equality.
    """
    page,dest,other=strip(hook)["inner"]
    expect(page,"operator=")
    expect(dest,"this.page.history.restored")
    source,dest,closure=strip(other)["inner"]
    expect(source,"operator=")
    expect(dest,"this.sourceHistory.restored")
    body=strip(closure)["inner"][-1]["inner"]
    quiet=lower(early(body[0],None),{"this.contentDirty":"(needsWrite h)","this.loading":"(loadingView h)"})
    test,mirror=body[1]["inner"]
    reverse=lower(expr(test),{
        ("this.replayingPair",("this.inSource",)):"(pairActive h)",
        "this.pairedHistory.undone":"(alreadyUndone h)","this.projectedDraft":"(projected h)",
        ("this.pendingSection.operator bool",):"(pendingSection h)",
        ("this.draft.changed",):"(draftChanged h)",
        ("this.draft.current",("this.page.document",),("this.source.document",)):"(sameViews h)",
        ("sameSnapshot","this.pairedHistory.baseline","this.markdown"):"(baselineHeld h)",
        ("sameSnapshot",("saved.text",),"this.markdown"):"(heldSnapshot h host target)",
        ((("saved.rich",),"isEmpty"),):"(Nat.eqb (length (cache target)) 0)",
        ("this.html.isEmpty",):"(Nat.eqb (length (cache (image host))) 0)"})
    done,revert,choose,clean,notify,end=mirror["inner"]
    expect(done,("=","this.pairedHistory.undone",True))
    expect(revert,("this.draft.reverse","this.pairedHistory.inverse"))
    expect(choose["inner"][0],("this.inSource",))
    expect(clean,("=","this.contentDirty",False))
    returned(end,None)
    def signal(n,kind,args):
        expect(n["inner"][0],("this."+kind+".operator bool",))
        expect(n["inner"][1],("operator()","this."+kind,*args))
    signal(notify,"reverted",())
    expect(body[20],("=","this.contentDirty",False))
    expect(body[21],("this.editedFences.clear",))
    bodyView,setup,raw=body[22]["inner"]
    expect(bodyView,("!",("this.inSource",)))
    _,reuse,exact,install=setup["inner"]
    expect(init(exact,"exact"),("&&",("recorded.operator bool",),
           ("==",((("operator->","recorded"),"size"),),("-",((("this.page.document",),"characterCount"),),"1"))))
    expect(install,("this.deferBodyExport",("if",("resumed.operator bool",),("operator*","resumed"),
           ("if","exact",("operator*","recorded"),("if","reuse","this.bodyBaseline.visible.text",("rect",)))),
           ("&","saved"),"default"))
    same,restore,edited=body[23:]
    compare=lower(expr(same["inner"][0]),{
        ("operator==",("saved.text",),"this.markdown"):"(equalUnits (content target) (content (image host)))",
        ("operator==",("saved.rich",),"this.html"):"(equalUnits (cache target) (cache (image host)))"})
    signal(same["inner"][1]["inner"][0],"reverted",())
    returned(same["inner"][1]["inner"][1],None)
    expect(restore["inner"][0],("!",("restore","this.committed","saved")))
    retry,done=restore["inner"][1]["inner"]
    expect(retry,("=","this.contentDirty",True))
    returned(done,None)
    signal(edited,"edited",(("this.serializedText","this.markdown"),"this.html"))
    tail=history["step"][-3]["inner"]
    expect(tail[0],"rejoin")
    expect(tail[2]["inner"][0],("&&",("version.operator bool",),("this.restored.operator bool",)))
    expect(tail[2]["inner"][1],("operator()","this.restored",("operator*","version"),"geometryBase","visible"))
    return f"""
Definition dormant h := {quiet}.
Definition reverseOnly h host target := {reverse}.
Definition sameValue host target := {compare}.
Definition onRestored cap repair readings host h target :=
 if dormant h then outcome (Some host) (needsWrite h) Silent else
 if reverseOnly h host target then outcome (Some host) false (onRevert h) else
 if sameValue host target then outcome (Some host) false (onRevert h) else
 let '(ok,afterCall):=doRestore cap repair readings host target in
 if ok then outcome afterCall false (onEdit h)
 else outcome afterCall true Silent.
"""
