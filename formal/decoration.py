"""Frame-local publication of continuous decoration segments."""
if __package__:
    from .frames import methods,expect,init,returned,early,checked,expr
    from .viewport import editor_declaration,unique
else:
    from frames import methods,expect,init,returned,early,checked,expr
    from viewport import editor_declaration,unique


def extract_decoration():
    m=methods("editor/editor.h","Rendering::Viewpoint",dict(collectDecorations=3))
    for name in ("publish","combine","sameBand"):
        n=editor_declaration("textdecoration.h","TextDecoration::"+name,
                             "FunctionTemplateDecl" if name=="publish" else "FunctionDecl",name)
        if name=="publish":
            n=n["inner"][1]
        m[name]=n["inner"][-1]["inner"]
    return lower(m)


def lower(m):
    collect=m["collectDecorations"]
    expect(init(collect[1],"layout"),("if","window",("window.paintLines",("block.blockNumber",)),("block.layout",)))
    expect(collect[3],("collect","frame.highlights","block","layout","box",("frame.viewport.translated","frame.offset")))
    expect(collect[-1],("publish","segments","layout","frame.decorations"))
    returned(unique(m["sameBand"]),("&&",("==","a.row","b.row"),("==","a.kind","b.kind")))
    returned(unique(m["combine"]),("fields",("if",("==","kind","Under"),("qMax","a.y","b.y"),
                  ("qMin","a.y","b.y")),("qMax","a.weight","b.weight")))
    ignore,order,ime,count,temporary,bridge,loop=m["publish"]
    checked(early(ignore,None)==("runs.isEmpty",),"empty pass")
    expect(init(ime,"ime"),("layout.preeditAreaPosition",))
    expect(init(count,"count"),("construct","int",((("layout.preeditAreaText",),"size"),)))
    head,rule,edge,j,scan,paint=loop["inner"][-1]["inner"]
    expect(init(head,"head"),("runs.at","i"))
    expect(init(rule,"rule"),"head.stroke")
    expect(init(edge,"edge"),"head.right")
    expect(init(j,"j"),("+","i","1"))
    expect(scan["inner"][2],("<","j",("runs.size",)))
    expect(scan["inner"][3],("++","j"))
    next_,stop,extend,update=scan["inner"][-1]["inner"]
    expect(init(next_,"next"),("runs.at","j"))
    expect(stop["inner"][0],("||",("!",("sameBand","head","next")),("&&",(">","next.left","edge"),
                                      ("!",("bridge","head.row","edge","next.left")))))
    checked(stop["inner"][1]["kind"]=="BreakStmt","end of band")
    expect(extend,("=","edge",("qMax","edge","next.right")))
    expect(update,("operator=","rule",("combine","head.kind","rule","next.stroke")))
    expect(paint["inner"][0],("<","i","j"))
    first,right,merge,store=paint["inner"][1]["inner"]
    expect(init(first,"a"),("runs.at",("++","i")))
    expect(init(right,"right"),"a.right")
    entry=("runs.at","i")
    expect(merge["inner"][0],("&&",("&&",("<","i","j"),("operator==",(entry,"ink"),"a.ink")),
                                  ("<=",(entry,"left"),"right")))
    extend,step=merge["inner"][1]["inner"]
    expect(extend,("=","right",("qMax","right",(entry,"right"))))
    expect(step,("++","i"))
    expect(store,("out.append",("fields",("rect","a.left","rule.y","right","rule.y"),"rule.weight","a.ink")))
    return program


program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender.
(* Use common order ranks for observed finite coordinates and weights.
   No assumption about the placement of IME endpoints or font choices. *)
Record Rule:=rule { y:nat; weight:nat }.
Record Segment:=segment { row:nat; kind:nat; low:nat; high:nat; ink:nat; stroke:Rule }.
Definition sameBand a b:=andb (Nat.eqb (row a) (row b)) (Nat.eqb (kind a) (kind b)).
Definition combine k a b:=rule (if Nat.eqb k 0 then Nat.max (y a) (y b) else Nat.min (y a) (y b))
                              (Nat.max (weight a) (weight b)).
Definition Bridge:=nat->nat->nat->bool.
Fixpoint measure (bridge:Bridge) head edge current rest:list Segment*Rule*list Segment:=
 match rest with
 | []=>([],current,[])
 | h::t=>if orb (negb (sameBand head h))
    (andb (Nat.ltb edge (low h)) (negb (bridge (row head) edge (low h))))
    then ([],current,rest) else
    let '(joined,r,more):=measure bridge head (Nat.max edge (high h))
                      (combine (kind head) current (stroke h)) t in (h::joined,r,more)
 end.
Fixpoint edge color last rest:nat*list Segment:=
 match rest with
 | []=>(last,[])
 | h::t=>if andb (Nat.eqb (ink h) color) (Nat.leb (low h) last)
         then edge color (Nat.max last (high h)) t else (last,rest) end.
Fixpoint paint fuel r xs:list Segment:=
 match fuel,xs with
 | S k,h::t=>let '(until,more):=edge (ink h) (high h) t in
    segment (row h) (kind h) (low h) until (ink h) r::paint k r more
 | _,_=>[] end.
Fixpoint publish fuel bridge xs:list Segment:=
 match fuel,xs with
 | S k,h::t=>let '(joined,r,more):=measure bridge h (high h) (stroke h) t in
    paint (S (length joined)) r (h::joined)++publish k bridge more
 | _,_=>[] end.
"""
