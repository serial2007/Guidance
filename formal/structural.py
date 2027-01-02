"""Routing from incomplete owner partitions to the structural writer.

A miss is represented by None on the fast route only. The general branch
has a mandatory live fallback. No new admission or failure channel is
added to the public operation.
"""
if __package__:
    from .reconciliation import resolve
    from .viewport import lower
    from .frames import methods, init, checked, returned, expect, early, arrow, expr, strip
else:
    from reconciliation import resolve
    from viewport import lower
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
    expect(s[2],("copy",("this.page.document",),("&","parsed")))
    expect(s[3],("this.importBody",("&","parsed"),"candidate",("defaultValue","const QString"),
           "Metadata","default","default","default"))
    returned(s[4],("this.sameDocument",("this.page.document",),"parsed"))
    checked(len(s)==5,"forward the actual imported document")
    mode,*s=m["sameDocument"]
    expect(init(mode,"pure"),"this.page.pureMarkdown")
    checked(early(s[0],False)==("operator!=",("parsed.toRawText",),("live.toRawText",)),"raw payload")
    checked(early(s[1],False)==("!=",("parsed.blockCount",),("live.blockCount",)),"row count")
    checked(early(s[2],False)==("!",("sameDocumentLayout","live",("&","parsed"),"pure")),
            "shared frame comparison")
    checked(len(s)==4,"no unexamined replay exit")
    layout,=m["sameDocumentLayout"]
    checked(layout["kind"]=="ReturnStmt", "layout decision")
    layout_gate=lower(expr(layout["inner"][0]),{
        ("same","live","parsed"):"sameSettings",
        ("sameGrids","live","parsed","pure"):"sameTables"})
    lefts,rights,counts,loop,ok=m["sameGrids"]
    expect(init(lefts,"grids"),("tables","live"))
    expect(init(rights,"restored"),("tables","candidate"))
    checked(early(counts,False)==("!=",("grids.size",),("restored.size",)),"frame count")
    returned(ok,True)
    start,_,bound,inc,guard=loop["inner"]
    expect(init(start,"i"),"0")
    expect(bound,("<","i",("grids.size",)))
    expect(inc,("++","i"))
    left=("operator[]","grids","i")
    right=("operator[]","restored","i")
    shape=("||",("!=",((left,"rows"),),((right,"rows"),)),
                ("!=",((left,"columns"),),((right,"columns"),)))
    checked(early(guard,False)==("||",("||",shape,("operator!=",("columnAlignment",left),("columnAlignment",right))),
            ("&&",("!","pure"),("!",("sameLayout",left,right)))),"alignment and layout")
    returned(s[3],("sameRows","pure",("live.begin",),("live.lastBlock",),("parsed.begin",),("parsed.lastBlock",)))
    f=m["flushContent"]
    expect(init(f[9],"indexedSave"),("||","indexed",("this.saveWrittenBody",)))
    expect(f[12]["inner"][0],"indexedSave")
    mode,_,body=f[12]["inner"][2]["inner"]
    expect(mode,("||",("this.inSource",),"pairedBody"))
    steps=body["inner"]
    expect(init(steps[14],"structural"),("if",("literalCells.operator bool",),("rect",),
           ("this.structuralSpelling","exported")))
    body_program=resolve(steps,m["literalCellSource"])
    returned(init(steps[16],"saveBody")["inner"][-1]["inner"][-1],
             ("this.publishOwnedBody","owners","text","map","nextHtml"))
    checked(early(steps[17],None)==("!",("operator()","saveBody")),"publish before baseline reset")
    g=m["bodyGapSpelling"]
    expect(init(g[3],"original"),("source.sliced","grant.first",("-","grant.last","grant.first")))
    returned(init(g[4],"splice")["inner"][-1]["inner"][0],
             ((("original.toString",),"replace"),("-","first","grant.first"),("-","last","first"),"value"))
    expect(init(g[19],"left"),("qBound","a",("if",("<","input.first","0"),"a","input.first"),"z"))
    expect(init(g[20],"right"),("if","removed",("qBound","left",
           ("if",("<","input.last","0"),"z",("+","input.last","1")),"z"),"left"))
    return """From Corelib Require Import Lists.ListDef.
Require Import EditRender OwnerPath RecoveryPath.
Definition layoutGate (sameSettings sameTables:bool):="""+layout_gate+""".
Record Grid := grid { height:nat; width:nat; alignment:Text; layout:Text }.
Definition gridKey g := height g::width g::alignment g.
Record Projection := projection { rawText:Text; rows:list Block; tables:list Grid }.
Fixpoint sameGrids (pure:bool) (a b:list Grid) :=
 match a,b with
 | [],[]=>true
 | x::xs,y::ys=>andb (andb (equal (gridKey x) (gridKey y))
                           (orb pure (equal (layout x) (layout y)))) (sameGrids pure xs ys)
 | _,_=>false end.
Definition renderGate pure a b n m gs hs matchRows :=
 andb (andb (equal a b) (Nat.eqb n m)) (andb (sameGrids pure gs hs) matchRows).
Definition equivalent pure a b :=
 renderGate pure (rawText a) (rawText b) (length (rows a)) (length (rows b))
            (tables a) (tables b) (sameOwner (rows a) (rows b)).
Definition structuralSpelling (current sized:bool) (hit:Text->bool) (draft:option Text) :=
 if andb current sized then
   match draft with
   | Some t=>if hit t then Some t else None
   | None=>None end
 else None.
""" + body_program + """
Definition clamp a v z := Nat.max a (Nat.min v z).
Definition inner a z (x y:option nat) (erased:bool) :=
 let l:=clamp a (match x with Some i=>i | None=>a end) z in
 let h:=if erased then clamp l (match y with Some i=>S i | None=>z end) z else l in (l,h).
Definition replaceInside (source:Text) start stop left right value :=
 splice (selected source start (stop-start)) (left-start) (right-left) value.
"""


def source_ranges(statements,root):
    """Coordinates of the actual refusal expressions, not the line of
    the common return instruction into which Clang may have folded them."""
    source=(root/"src/editor/editor.h").read_bytes()
    rows=[]
    for step in statements:
        test=step["inner"][0]
        if step["kind"]=="IfStmt":
            form=early(step,False)
            checked(form[0] in ("!","operator!=","!="),"unknown refusal polarity")
            bit=form[0]=="!"
        else:
            checked(step["kind"]=="ReturnStmt","unaccounted check statement")
            bit=True
        loc=test["range"]
        def point(at):
            offset=loc[at]["offset"]
            checked(0<=offset<len(source),"operator outside captured source")
            row=source.count(b"\n",0,offset)+1
            column=offset-source.rfind(b"\n",0,offset)
            if at=="end":
                column+=loc[at]["tokLen"]-1
            return f"({row},{column})"
        rows.append(f"({point('begin')},{point('end')},{str(bit).lower()})")
    return "\nDefinition sourceGates:list ((nat*nat)*(nat*nat)*bool):=\n "+"::\n ".join(rows)+"::[].\n"


def extract_structural():
    m=methods("editor/editor.h","Editor",{"structuralSpelling":1,"rendersAsEdited":2,"sameDocument":2,"sameDocumentLayout":3,
        "flushContent":1,"bodyGapSpelling":3,"literalCellSource":4})
    m.update(methods("document/ownercomparison.h","Markdown::OwnerComparison",{"sameGrids":3}))
    if __package__:
        from .viewport import ROOT
    else:
        from viewport import ROOT
    return structural(m)+source_ranges(m["sameDocument"][1:],ROOT)
