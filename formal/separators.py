"""Project the structural token installed after lexical alignment.

The old row binding, retained runs, and physical source are distinct
inputs. A cursor-map guess can only survive on an unbound column.
"""
if __package__:
    from .frames import methods, init, expect, expr, checked, strip
else:
    from frames import methods, init, expect, expr, checked, strip


def registry(m):
    gate,defs,lookup,insert=m["bindOwner"]
    expect(gate["inner"][0],("||",("||",("||",("||",("<","start","0"),("<","stop","0")),
        ("<","first","0")),("<","past","0")),("!",("owner","start","stop",("this.plain.size",),"first","past","size"))))
    checked([(x["name"],[expr(k) for k in strip(x["inner"][-1])["inner"]]) for x in defs["inner"]]
            ==[("old",["start","stop"]),("raw",["first","past"])],"two independent intervals")
    expect(init(lookup,"it"),("this.owners.find","old"))
    test,store,clash=insert["inner"]
    expect(test,("operator==","it",("this.owners.end",)))
    expect(store,("this.owners.insert","old","raw"))
    expect(clash["inner"][0],("operator!=",("it.value",),"raw"))
    expect(clash["inner"][1],("operator=",("it.value",),("rect",("-","1"),("-","1"))))
    lookup,reject,done=m["ownerAt"]
    fn,key=strip(init(lookup,"it"))["inner"]
    expect(fn,"this.owners.constFind")
    checked([expr(v) for v in strip(key)["inner"]]==["start","stop"],"exact pair lookup")
    expect(reject["inner"][0],("||",("operator==","it",("this.owners.cend",)),("<",(("operator->","it"),"first"),"0")))
    expect(done["inner"][0],("operator*","it"))
    start,lines,independent,rules,grids=m["bindOwners"]
    candidate,accepted=independent["inner"][-1]["inner"]
    expect(init(candidate,"range"),("this.item",("it.value",)))
    edge=("operator->","range")
    expect(accepted["inner"][0],("&&",("range.operator bool",),("==",(edge,"first"),("it.key",))))
    expect(accepted["inner"][1],("map.bindOwner",("it.value",),("it.value",),(edge,"first"),(edge,"last"),("source.size",)))
    initial,visit,rollback=m["bindItems"]
    expect(init(initial,"i"),"0")
    fn,flag,body=strip(visit)["inner"]
    expect(fn,"blocks.visit")
    expect(flag,"ListItem")
    guard,advance=strip(body)["inner"][-1]["inner"]
    expect(advance,("++","i"))
    expect(guard["inner"][0],("<","i",("this.index.items.size",)))
    rank,point,store,empty=guard["inner"][1]["inner"]
    expect(init(rank,"row"),("this.index.items.at","i"))
    expect(init(point,"end"),("-",("+",("b.position",),("b.length",)),"1"))
    expect(store,("this.items.insert","end","row"))
    expect(empty["inner"][0],("&&",("&&",("==",("b.length",),"1"),("!",("verbatim","b"))),
          ("!",((("construct","QTextCursor","b"),"currentTable"),))))
    expect(empty["inner"][1],("this.emptyItems.insert",("this.index.starts.at","row"),"end"))
    expect(rollback["inner"][0],("!=","i",("this.index.items.size",)))
    checked([expr(v) for v in rollback["inner"][1]["inner"]]==[("this.items.clear",),
        ("this.emptyItems.clear",)],"no ordinal pairing after mismatched list counts")
    expect(init(start,"start"),("-","1"))
    plain,open_,finish=lines["inner"][-1]["inner"]
    expect(plain["inner"][0],("!","line.fence"))
    emit,skip=plain["inner"][1]["inner"]
    checked(skip["kind"]=="ContinueStmt","one owner per body row")
    expect(open_["inner"][0],("<","start","0"))
    expect(open_["inner"][1],("=","start","line.body.first"))
    expect(finish["inner"][0],"line.finalRow")
    close,reset=finish["inner"][1]["inner"]
    expect(reset,("=","start",("-","1")))
    skip,grid,table=grids["inner"][-1]["inner"]
    expect(skip["inner"][0],("<",("this.frameEdges.at","i"),"0"))
    expect(init(grid,"grid"),("this.index.tables.at","i"))
    def interval(s,names):
        call,a,z,l,h,size=expr(s)
        checked(call=="map.bindOwner" and size==("source.size",),"raw capacity")
        return "(span "+" ".join(names[k] for k in (a,z,l,h))+")"
    cols={f"line.{kind}.{which}":f"({fn} ({key} r))"
          for kind,key in (("raw","ReceiptProgram.rawLine"),("enclosure","ReceiptProgram.enclosure"))
          for which,fn in (("first","fst"),("last","snd"))}
    cols.update({"line.body.first":"(ReceiptProgram.bodyStart r)","line.body.last":"(ReceiptProgram.bodyEnd r)","start":"start"})
    return {"@line@":interval(emit,cols),"@group@":interval(close,cols),
            "@ruler@":interval(rules["inner"][-1],{("it.key",):"i",
                       (("operator->","it"),"first"):"(RuleOwnerProgram.left r)",
                       (("operator->","it"),"last"):"(RuleOwnerProgram.right r)"}),
            "@frame@":interval(table,{("+",("this.frameEdges.at","i"),"1"):"(S edge)",
                       ("this.frameEnds.at","i"):"last_",
                       ("this.index.starts.at","grid.first"):"(offset first_)",
                       ("-",("this.index.starts.at",("+",("+","grid.first","grid.rows"),"1")),"1"):"(offset (first_+height+1)-1)"})}


def extract_separators():
    m=methods("editor/bodyowners.h","Logical::BodyOwners",dict(constrainSeparators=3,bindFence=6,bindLines=5,bindItems=1,bind=5,bindOwners=2))
    m.update(methods("document/sourceformat.h","SourceFormat::CursorMap",dict(bindOwner=5,ownerAt=2)))
    return lower(m)


def lower(m):
    branch=m["bindFence"][15]["inner"][-1]["inner"][5]
    expect(branch["inner"][0],("token.closes","marker"))
    writes=[expr(s) for s in branch["inner"][1]["inner"] if s["kind"]=="BinaryOperator"]
    checked(("=", (("this.lines.last",),"finalRow"),True) in writes,"record only matched closing row")
    index,_,cursor,loop,rules,empty,combine,sort,install=m["constrainSeparators"]
    expect(init(cursor,"retain"),("runs.begin",))
    expect(loop["inner"][1]["inner"][0]["inner"][-1],"this.lines")
    expect(index,("this.bindOwners","source","map"))
    final,ii,limit,advance,saved,stop,order,check,absent,a,z,update,emit=loop["inner"][-1]["inner"]
    def skip(s,cond):
        expect(s["inner"][0],cond)
        checked(s["inner"][1]["kind"]=="ContinueStmt","invalid source slot")
    expect(m["bind"][17],("this.emptyItems.clear",))
    expect(m["bind"][19]["inner"][1],("this.bindItems","blocks"))
    expect(m["bind"][20]["inner"][1]["inner"][0],("this.bindLines","source","body","literal","default","default"))
    register=m["bindLines"][6]["inner"][-1]["inner"][9]
    expect(register["inner"][0],("!","delimiter"))
    pos,valid=register["inner"][1]["inner"]
    expect(init(pos,"at"),("this.emptyItems.value",(("operator->","left"),"first"),("-","1")))
    expect(valid["inner"][0],(">=","at","0"))
    scan,invalid,store,move,again=valid["inner"][1]["inner"]
    expect(scan["inner"][0],("&&",("&&",("<","y","at"),("<","y",("body.size",))),("operator==",("body.at","y"),"10")))
    expect(scan["inner"][1],("++","y"))
    expect(invalid["inner"][0],("||",("||",("!=","y","at"),(">","at",("body.size",))),
        ("&&",("<","at",("body.size",)),("operator!=",("body.at","at"),"10"))))
    expect(store,("this.lines.append",("fields",("fields","at","at"),("operator*","left"),*("fieldDefault",)*6)))
    expect(move,("=","y",("+","at",("construct","int",("<","at",("body.size",))))))
    checked(again["kind"]=="ContinueStmt","no subsequent glyph consumed")
    skip(final,("!","line.finalRow"))
    expect(init(ii,"i"),"line.body.last")
    valid=("||",("||",("<","i","0"),(">=","i",("map.plain.size",))),("operator!=",("map.plain.at","i"),"10"))
    skip(limit,valid)
    here=("operator!=","retain","nullptr")
    first=(("operator*","retain"),"original")
    width=(("operator*","retain"),"length")
    expect(advance["inner"][0],("&&",here,("<=",("+",first,width),"i")))
    expect(advance["inner"][1],("operator++","retain"))
    expect(init(saved,"kept"),("&&",here,("<=",first,"i")))
    expect(init(stop,"outer"),"line.enclosure.last")
    skip(order,("||",("||",("<","line.raw.last","0"),(">=","line.raw.last","outer")),(">","outer",("source.size",))))
    expect(init(check,"physical"),("&&",("<","outer",("source.size",)),("operator==",("source.at","outer"),"10")))
    expect(absent["inner"][0],("!",("edgeAvailable","kept","physical")))
    slot=("operator[]","map.sourceStart","i")
    clear,again=absent["inner"][1]["inner"]
    expect(clear,("=",slot,("-","1")))
    checked(again["kind"]=="ContinueStmt","virtual exit")
    def call(node,var):
        cast,ty,term=expr(init(node,var))
        names={"edgeFirst","edgeLast"}
        args={"line.raw.last":"inner","outer":"outer","kept":"kept","physical":"physical"}
        checked(cast=="construct" and ty=="int" and term[0] in names,"kernel token bound")
        return "("+" ".join([term[0]]+[args[k] for k in term[1:]])+")"
    lo,hi=call(a,"a"),call(z,"z")
    expect(update,("=",slot,"a"))
    expect(emit,("fixed.append",("fields","a","a","z")))
    key,row,guard,update,emit=rules["inner"][-1]["inner"]
    expect(init(key,"i"),("it.key",))
    expect(init(row,"range"),("it.value",))
    skip(guard,("||",("||",("||",valid,("<","range.first","0")),(">=","range.first","range.last")),(">","range.last",("source.size",))))
    expect(update,("=",slot,"range.first"))
    expect(emit,("fixed.append",("fields","range.first","range.first",("-","range.last","1"))))
    expect(empty["inner"][0],("fixed.isEmpty",))
    expect(combine,("fixed.append","map.compounds"))
    sort=strip(sort)
    checked([expr(v) for v in sort["inner"][:-1]]==["stable_sort",("fixed.begin",),("fixed.end",)],"structural token first")
    cmp=strip(sort["inner"][-1])["inner"][-1]["inner"][0]
    expect(cmp["inner"][0],("<","a.anchor","b.anchor"))
    expect(install,("operator=","map.compounds",("move","fixed")))
    code=PROGRAM.replace("@lo@",lo).replace("@hi@",hi)
    for key,value in registry(m).items():
        code=code.replace(key,value)
    return code


PROGRAM="""From Corelib Require Import Lists.ListDef.
Require Import EditRender Native ColumnKernel.
Require Origins GapBinding LocationLoop ReceiptProgram RuleOwnerProgram.
Fixpoint retained (runs:list GapBinding.retained) i :=
 match runs with
 | []=>false
 | (r,_)::more=>if Nat.leb (Origins.original r+Origins.width r) i then retained more i
                else Nat.leb (Origins.original r) i end.
Record Span:=span {bodyLeft:nat; bodyRight:nat; rawLeft:nat; rawRight:nat}.
Fixpoint intervals (rows:list ReceiptProgram.SourceLine) active :=
 match rows with
 | []=>[]
 | r::t=>
   if ReceiptProgram.fenced r then
     let start:=match active with None=>ReceiptProgram.bodyStart r|Some i=>i end in
     if ReceiptProgram.finalRow r then @group@::intervals t None else intervals t (Some start)
   else @line@::intervals t active end.
Definition ruler (entry:nat*RuleOwnerProgram.Row):=let '(i,r):=entry in @ruler@.
(* Frame numbers come from the table inventory. Missing or negative frame
   edges are absent, not positions supplied by the writer. *)
Definition Frame:=(nat*nat*nat*nat)%type.
Definition grid (offset:nat->nat) (t:Frame):=
 let '(edge,last_,first_,height):=t in @frame@.
Require CapturedRows FragmentState SemanticProgram.
Fixpoint itemRanks k (xs:FragmentState.Blocks) at_ :list (option nat) :=
 match xs with
 | []=>[]
 | h::t=>
   let r:=CapturedRows.roleOf k h in
   let tail:=itemRanks k t (at_+FragmentState.blockLength h) in
   match SemanticProgram.listing r with
   | None=>tail
   | Some _=>
     match FragmentState.letters h,SemanticProgram.cell r with
     | [],None=>(if orb (SemanticProgram.literal r) (SemanticProgram.code r) then None else Some at_)::tail
     | _,_=>None::tail end end end.
Fixpoint itemSpans (offset:nat->nat) (ordinals:list nat) (ranks:list (option nat)) :=
 match ordinals,ranks with
 | i::rest,Some p::more=>span p p (offset i) (offset (S i)-1)::itemSpans offset rest more
 | _::rest,None::more=>itemSpans offset rest more
 | _,_=>[] end.
Definition pinnedItems offset ranks ordinals:=
 if Nat.eqb (length ranks) (length ordinals) then itemSpans offset ordinals ranks else [].
Definition ranges rows rules frames offset ranks ordinals :=
 intervals rows None++pinnedItems offset ranks ordinals++map ruler rules++map (grid offset) frames.
Definition matches visible size x z s:=
 andb (ColumnKernel.owner (bodyLeft s) (bodyRight s) visible (rawLeft s) (rawRight s) size)
      (andb (Nat.eqb x (bodyLeft s)) (Nat.eqb z (bodyRight s))).
Inductive Lookup:=Missing|Conflict|Bound (a z:nat).
Definition add a z state:=
 match state with
 | Missing=>Bound a z
 | Conflict=>Conflict
 | Bound l h=>if andb (Nat.eqb a l) (Nat.eqb z h) then state else Conflict end.
Fixpoint lookup visible size x z xs :=
 match xs with
 | []=>Missing
 | s::t=>let tail:=lookup visible size x z t in
          if matches visible size x z s then add (rawLeft s) (rawRight s) tail else tail end.
Definition slot visible size xs d:=
 match lookup visible size (GapBinding.oldFirst d) (GapBinding.oldLimit d) xs with
 | Bound a z=>Some (a,z)|_=>None end.
Inductive Binding :=
 | Plain
 | Bar (a z:nat)
 | Exit (inner outer:nat) (kept physical:bool).
Definition classify (source body:Text) rows rules runs i :=
 if andb (Nat.ltb i (length body)) (Nat.eqb (get body i) LF) then
 match RuleOwnerProgram.ruleAt i rules with
 | Some r=>if RuleOwnerProgram.inside source r
           then Bar (RuleOwnerProgram.left r) (RuleOwnerProgram.right r) else Plain
 | None=>match ReceiptProgram.readLine rows i with
    | None=>Plain
    | Some itemRow=>
       let inner:=snd (ReceiptProgram.rawLine itemRow) in
       let outer:=snd (ReceiptProgram.enclosure itemRow) in
       if andb (andb (ReceiptProgram.finalRow itemRow) (Nat.eqb (ReceiptProgram.bodyEnd itemRow) i))
               (andb (Nat.ltb inner outer) (Nat.leb outer (length source)))
       then Exit inner outer (retained runs i)
              (andb (Nat.ltb outer (length source)) (Nat.eqb (get source outer) LF))
       else Plain end end
 else Plain.
Definition resolve edge lexical :=
 match edge with
 | Plain=>lexical
 | Bar a z=>Some (LocationLoop.token a a (z-1))
 | Exit inner outer kept physical=>
    if edgeAvailable kept physical then
      let a:=@lo@ in Some (LocationLoop.token a a @hi@)
    else None
 end.
"""
