"""Routing from incomplete owner partitions to the structural writer.

A miss is represented by None on the fast route only. The general branch
has a mandatory live fallback. No new admission or failure channel is
added to the public operation.
"""
if __package__:
    from .frames import methods, init, checked, returned, expect, early, arrow, expr, strip
else:
    from frames import methods, init, checked, returned, expect, early, arrow, expr, strip


def structural(m):
    empty=("defaultValue","std::optional<QString>")
    base,check,draft,missing,candidate,match,done=m["structuralSpelling"]
    expect(init(base,"base"),"this.bodyBaseline.visible")
    checked(early(check,empty)==("||",("||",("!",("this.bodyBasis.operator bool",)),
            ("!",("sameSnapshot",(arrow("this.bodyBasis","text"),),"this.markdown"))),
            ("!=",("base.runs.covered",),("-",((("this.page.document",),"characterCount"),),"1"))),
            "live revision and length")
    expect(init(draft,"draft"),("this.freezeWrittenBody","base.runs","default"))
    checked(early(missing,empty)==("!",("draft.operator bool",)),"no draft")
    expect(init(candidate,"candidate"),("spelling","draft"))
    checked(early(match,"candidate")==("&&",("candidate.operator bool",),
            ("this.rendersAsEdited",("operator*","candidate"),"exported")),"re-read the entire candidate")
    returned(done,empty)
    s=m["rendersAsEdited"]
    expect(s[2],("this.importBody",("&","parsed"),"candidate",("defaultValue","const QString"),
           "Metadata","default","default","default"))
    expect(init(s[3],"live"),("this.page.document",))
    for branch,condition in [(s[4],("operator!=",("parsed.toRawText",),("live.toRawText",))),
                             (s[5],("!=",("parsed.blockCount",),("live.blockCount",))),
                             (s[8],("!=",("grids.size",),("restored.size",)))]:
        checked(early(branch,False)==condition,"structural shape")
    start,_,bound,inc,guard=s[9]["inner"]
    expect(init(start,"i"),"0")
    expect(bound,("<","i",("grids.size",)))
    expect(inc,("++","i"))
    left=("operator[]","grids","i")
    right=("operator[]","restored","i")
    checked(early(guard,False)==("||",("operator!=",("columnAlignment",left),("columnAlignment",right)),
            ("&&",("!","this.page.pureMarkdown"),("!",("sameLayout",left,right)))),"alignment and layout")
    returned(s[10],("this.sameOwner",("live.begin",),("live.lastBlock",),("parsed.begin",),("parsed.lastBlock",)))
    f=m["flushContent"]
    expect(init(f[9],"indexedSave"),("||","indexed",("this.saveWrittenBody",)))
    expect(f[12]["inner"][0],"indexedSave")
    mode,_,body=f[12]["inner"][2]["inner"]
    expect(mode,("||",("this.inSource",),"pairedBody"))
    steps=body["inner"]
    expect(init(steps[14],"structural"),("if",("literalCells.operator bool",),("rect",),
           ("this.structuralSpelling","exported")))
    node=init(steps[15],"projected")
    for name in ("literalCells","structural"):
        cond,selected,next_=strip(node)["inner"]
        expect(cond,(name+".operator bool",))
        expect(selected,("rect",("operator*",name),True))
        node=next_
    expect(strip(node)["inner"][0],("&&",("sibling.operator bool",),
           ("this.rendersAsEdited",("operator*","sibling"),"exported")))
    expect(strip(strip(node)["inner"][-1])["inner"][0],("&&",("operator==","this.bodyBaseline.exported","exported"),
           ("this.rendersAsEdited","this.markdown","exported")))
    returned(init(steps[16],"saveBody")["inner"][-1]["inner"][-1],
             ("this.publishOwnedBody","owners","text","map","nextHtml"))
    checked(early(steps[17],None)==("!",("operator()","saveBody")),"publish before baseline reset")
    g=m["bodyGapSpelling"]
    expect(init(g[3],"original"),("source.sliced","grant.first",("-","grant.last","grant.first")))
    returned(init(g[4],"splice")["inner"][-1]["inner"][0],
             ((("original.toString",),"replace"),("-","first","grant.first"),("-","last","first"),"value"))
    expect(init(g[17],"left"),("qBound","a",("if",("<","input.first","0"),"a","input.first"),"z"))
    expect(init(g[18],"right"),("if","removed",("qBound","left",
           ("if",("<","input.last","0"),"z",("+","input.last","1")),"z"),"left"))
    return """From Corelib Require Import Lists.ListDef.
Require Import EditRender OwnerPath RecoveryPath.
Record Grid := grid { alignment:Text; layout:Text }.
Record Projection := projection { rawText:Text; rows:list Block; tables:list Grid }.
Fixpoint sameGrids (pure:bool) (a b:list Grid) :=
 match a,b with
 | [],[]=>true
 | x::xs,y::ys=>andb (andb (equal (alignment x) (alignment y))
                           (orb pure (equal (layout x) (layout y)))) (sameGrids pure xs ys)
 | _,_=>false end.
Definition equivalent pure a b :=
 andb (andb (equal (rawText a) (rawText b))
            (Nat.eqb (length (rows a)) (length (rows b))))
      (andb (sameGrids pure (tables a) (tables b)) (sameOwner (rows a) (rows b))).
Definition structuralSpelling (current sized:bool) pure view (parse:Text->Projection) (draft:option Text) :=
 if andb current sized then
   match draft with
   | Some t=>if equivalent pure view (parse t) then Some t else None
   | None=>None end
 else None.
Definition projectBody (literal structural sibling:option Text) old general sameExport
                        (matches:Text->bool) :=
 match literal with
 | Some x=>x
 | None=>match structural with
   | Some x=>x
   | None=>let fallback:=if andb sameExport (matches old) then old else general in
     match sibling with Some x=>if matches x then x else fallback | None=>fallback end
   end end.
Definition clamp a v z := Nat.max a (Nat.min v z).
Definition inner a z (x y:option nat) (erased:bool) :=
 let l:=clamp a (match x with Some i=>i | None=>a end) z in
 let h:=if erased then clamp l (match y with Some i=>S i | None=>z end) z else l in (l,h).
Definition replaceInside (source:Text) start stop left right value :=
 splice (selected source start (stop-start)) (left-start) (right-left) value.
"""


def extract_structural():
    return structural(methods("editor/editor.h","Editor",{"structuralSpelling":1,"rendersAsEdited":2,
        "flushContent":1,"bodyGapSpelling":3}))
