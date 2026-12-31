"""Lower the direct mutation methods to state transitions, with value flow.

The transition reads the weak ticket at both program points. It never takes
an 'accepted', 'assembled', or 'committed' flag. The assembly result is
computed by the builder. The dependent metadata routine is a separate call.
"""
if __package__:
    from .frames import init, expect, returned, early, arrow
    from .native import declaration, checked
    from .viewport import expr, lower, unique, strip, walk
    from .grants import statements
else:
    from frames import init, expect, returned, early, arrow
    from native import declaration, checked
    from viewport import expr, lower, unique, strip, walk
    from grants import statements


def access(edit, doc, version):
    for api, reads in [(doc, dict(text="this.state.content",rich="this.state.cache",pieces="this.state.spelling")),
                       (version,dict(text=("this.source.get",),rich=("this.cache.get",)))]:
        for name,value in reads.items():
            returned(unique(statements(api,name)),value)
    ctor=unique(x for x in edit["inner"] if x["kind"]=="CXXConstructorDecl" and
                x["type"]["qualType"]=="void (Document &)")
    base=unique(x for x in ctor["inner"] if "baseInit" in x)
    expect(unique(base["inner"]),("document.text",))
    mem={x["anyInit"]["name"]:expr(unique(x["inner"])) for x in ctor["inner"] if "anyInit" in x}
    checked(mem["endingBasis"]=="document.state.endingBasis" and mem["spelling"]==("document.pieces",)
            and mem["builder"]==("this.read",),"both edit projections originate at the issued root")
    returned(unique(statements(edit,"begin")),("rect","document","origins","size","map","default"))
    returned(unique(statements(edit,"version")),("rect",("document.text",),("document.rich",),("document.pieces",)))
    fresh,load,read=statements(edit,"imported")
    expect(init(fresh,"fresh"),("defaultValue","Document"))
    expect(load,("load","fresh","initial",("defaultValue","QString")))
    returned(read,("version","fresh"))
    guard,finish=statements(edit,"serialized")
    different,convert=guard["inner"]
    expect(different,("operator!=",("document.text",),"text"))
    copy,normalize,reject=convert["inner"]
    expect(init(copy,"logical"),"text")
    member,cr,lf,flags=strip(normalize)["inner"]
    checked(member["name"]=="replace" and list(map(expr,[cr,lf,flags]))==["13","10","default"],
            "second line-ending conversion")
    call,old,new,flags=strip(unique(member["inner"]))["inner"]
    expect(call,"logical.replace")
    expect(flags,"default")
    for arg,literal in ((old,r'"\r\n"'),(new,r'"\n"')):
        checked([x["value"] for x in walk(arg) if x.get("kind")=="StringLiteral"]==[literal],
                "first line-ending conversion")
    checked(early(reject,("defaultValue","std::optional<Version>"))==
            ("operator!=","logical",("document.text",)),"reject non-equivalent serialization")
    returned(finish,("rect","text",("document.rich",)))
    return """Definition snapshotOf d :=
  rootState (content d) (Pieces.spelling d) (cache d) [].
Definition importText x := snapshotOf (nativeLoad x []).
Definition serializedText d raw :=
  if sameText (content d) raw then Some (nativeLoad raw (cache d))
  else if sameText (normalized raw) (content d) then Some (nativeLoad raw (cache d))
  else None.
"""


def publish(edit):
    # Read the C++ aggregate in its actual order. Two Text fields swapped
    # by the implementation type-check and must be rejected by the theorem.
    build,guard,install,ok=statements(edit,"publish")
    kind,*items=expr(init(build,"next"))
    checked(kind=="fields" and len(items)==4,"complete snapshot")
    operands={("move","output.text"):"(output b)",("ownedText",("move","rich")):"rich",
              ("move","this.spelling"):"(tree b)","this.endingBasis":"(endingBasis (WriteState.basis tx))"}
    # NativeRoot stores spelling immediately after content, unlike Snapshot.
    if __package__:
        from .native import declaration as lookup
    else:
        from native import declaration as lookup
    snapshot=lookup("SourceEdit::Document::Snapshot",complete=True)
    fields=[x["name"] for x in snapshot["inner"] if x.get("kind")=="FieldDecl"]
    checked(set(fields)=={"content","cache","spelling","endingBasis"} and len(fields)==4,
            "snapshot fields")
    values=dict(zip(fields,items,strict=True))
    packed=" ".join(operands[values[k]] for k in ("content","spelling","cache","endingBasis"))
    stop=lower(early(guard,False),{("this.current",True):"(isCurrent tx approved true live)"})
    expect(install,("install","this.target",("move","next")))
    returned(ok,True)
    validation,assemble,empty,finish=statements(edit,"commit")
    assign,left,right=expr(validation)
    checked((assign,left)==("=","this.valid"),"poison on stale version")
    current=lower(right,{("this.current","this.staged"):"(isCurrent tx (valid tx) (staged tx) (atStart r))"})
    expect(init(assemble,"result"),((("move",("*","this")),"assemble"),))
    checked(early(empty,False)==("!",("result.operator bool",)),"no publishing failed assembly")
    returned(finish,((("move",("*","this")),"publish"),
                ("construct","Completed",("move",("operator*","result"))),("move","rich")))
    gate,*_=statements(edit,"assemble")
    invalid=lower(early(gate,("defaultValue","std::optional<QString>")),
                  {"this.valid":"approved","this.staged":"(staged tx)"})
    return f"""Definition isCurrent tx ok ready live :=
 match live with
 | None => false
 | Some doc=>nativeCurrent (ownerMatch (issued tx) (stamp doc)) ok ready
                    (snd (issued tx)) (snd (stamp doc))
 end.
Definition doInstall cap doc next := replaceRoot cap (stamp doc) next.
Definition doLoad cap doc text rich := doInstall cap doc (nativeLoad text rich).
Definition doReload cap capacity doc text rich saved mixed allow ds :=
 doInstall cap doc (nativeReload capacity (image doc) text rich saved mixed allow ds).
Definition doPublish cap tx approved live b rich :=
 let snapshot:=rootState {packed} in
 if {stop} then refuse live else
 match live with None=>refuse live | Some d=>doInstall cap d snapshot end.
Definition doAssemble (repair:Reconcile) tx (approved:bool) :=
 if {invalid} then None else
 let old:=content (WriteState.basis tx) in
 match nativeCommit old (pending tx) with
 | None=>None
 | Some value=>
   let b:=built value (privateTree tx) (applied tx) in
   Some (if reconcileRequired old value (map WriteState.receipt (applied tx))
         then repair old b else b)
 end.
Definition doCommit cap repair r tx rich :=
 let approved:={current} in
 match doAssemble repair tx approved with
 | None=>refuse (atStart r)
 | Some result=>doPublish cap tx approved (atSwap r) result rich
 end.
"""


def stages(edit):
    # Ownership of a changed version is fixed by restore itself. Do not
    # take a successful stage, a receipt, or a raw grant from its caller.
    start,grant,send=statements(edit,"restore")
    expect(init(start,"edit"),"document")
    expect(grant,("edit.grants.append",("fields","0",((("document.text",),"size"),))))
    returned(send,("&&",("edit.stageProposal",("version.text",),("&","version")),
                   ((("move","edit"),"commit"),("version.rich",))))
    returned(unique(statements(edit,"stage")),("this.stageProposal","proposal","nullptr"))
    use,done=statements(edit,"stageMapped")
    test,copy=use["inner"]
    select=lower(expr(test),{("<","this.rawLength","0"):"mapped",
                      (">",("hints.size",),"1"):"(Nat.ltb 1 (length hints))"})
    expect(copy,("operator=","this.rawRanges","hints"))
    returned(done,("this.stageProposal","proposal","nullptr"))
    repeat,mark,equal,missing,many,one,diff=statements(edit,"stageProposal")
    invalid=("=","this.valid",False)
    reject=lower(early(repeat,invalid),{"this.staged":"(staged tx)",
        (">=","this.rawLength","0"):"(negb mapped)",
        ("!=",("proposal.size",),"this.rawLength"):"(negb (Nat.eqb (length proposed) requested))"})
    expect(mark,("=","this.staged",True))
    same=lower(early(equal,"this.valid"),{"version":"false",
                ("operator==","proposal",("this.read",)):"(sameUnits proposed old)"})
    none=lower(early(missing,invalid),{"this.valid":"(valid tx)",("this.grants.isEmpty",):"(empty gs)"})
    multi=lower(early(many,("this.stageRanges","proposal","this.rawRanges")),
                {(">",("this.rawRanges.size",),"1"):"(Nat.ltb 1 (length ranges))"})
    expect(one["inner"][0],("==",("this.grants.size",),"1"))
    returned(diff,("this.stageRanges","proposal",("changes",("this.read",),"proposal")))
    return f"""Definition sameUnits s t := if sameText s t then true else false.
Definition empty {{A}} (xs:list A) := match xs with []=>true|_=>false end.
Definition chooseRanges mapped (raw hints:list Delta) := if {select} then hints else raw.
Definition multiStage capacity old proposed gs ds :=
 if andb (Nat.leb (length old) capacity) (Nat.leb (length proposed) capacity) then
  match stageRanges old proposed (within gs) ds 0 0 [],
        privatePieces capacity proposed ds 0 0 old with
  | Some value,Some root=>Some (built value root ds)
  | _,_=>None end
 else None.
Definition singleStage capacity old proposed g :=
 let a:=lo g in let z:=hi g in let v:=middleValue old proposed a z in
 match proposeOne old proposed a z with
 | Some value=>
   if pieceAllowed capacity old (Some a) (Some (z-a)) v
   then Some (built value (splice old a (z-a) v) [Some (a,a,z-a,length v)]) else None
 | None=>None end.
Definition stageProposal capacity tx (mapped:bool) requested gs ranges diff proposed :=
 let old:=content (WriteState.basis tx) in
 if {reject} then None else
 if {same} then if valid tx then Some (built old (privateTree tx) []) else None else
 if {none} then None else
 if {multi} then multiStage capacity old proposed gs ranges else
 match gs with
 | [g]=>singleStage capacity old proposed g
 | _=>multiStage capacity old proposed gs diff
 end.
Definition doStage cap tx mapped size gs ranges diff proposed :=
 stageProposal cap tx mapped size gs ranges diff proposed.
Definition doStageMapped cap tx mapped size gs raw hints diff proposed :=
 stageProposal cap tx mapped size gs (chooseRanges mapped raw hints) diff proposed.
Definition doRestore cap repair r doc v :=
 let old:=image doc in let n:=length (content old) in let t:=content v in
 match proposeOne (content old) t 0 n with
 | None=>refuse (atStart r)
 | Some result=>doCommit cap repair r
    (sealed (stamp doc) old (built result (Pieces.spelling v) [Some (0,0,n,length t)])) (cache v)
 end.
"""


def draft(edit):
    issued,delta,bad,root,apply,reject,project,done=statements(edit,"applyText")
    expect(init(issued,"issued"),"document")
    expect(init(delta,"delta"),("plan.change",))
    deny=lower(early(bad,False),{
        ("!=",("plan.before",),("base.runs.covered",)):"(negb (Nat.eqb issuedSize (length base)))",
        ("!=",("value.size",),"delta.added"):"(negb (Nat.eqb (length value) (added plan)))"})
    expect(init(root,"next"),"base.runs")
    expect(apply,("next.replace","delta.before","delta.removed",("move","value")))
    guard=lower(early(reject,False),{("encode","next"):"(encode next)",
                ("issued.current",True):"(isCurrent tx true true live)"})
    # The private candidate crosses the projection boundary. The live
    # root is unchanged until the independently captured receipt agrees.
    expect(project,("project",("move","next")))
    returned(done,True)
    return f"""Inductive DraftEffect :=
 | RejectInput | RejectEncoding (arg:Text) | Project (encoded prior:Text).
Definition doApplyText tx live issuedSize plan (base value:Text) (encode:Text->bool) :=
 if {deny} then RejectInput else
 let next:=splice base (position plan) (removed plan) value in
 if {guard} then RejectEncoding next else Project next base.
"""


def extract_write_exec(edit):
    return """From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Native NativeEdit Pieces IndexedRows GrantProgram Operations
 Lifetime WriteState SourceCall SourceCallProgram Endings PlanProgram.
""" + access(edit,declaration("SourceEdit::Document",True),declaration("SourceEdit::Version",True)) + (
    publish(edit)+stages(edit)+draft(edit))
