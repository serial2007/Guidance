"""Trace the authorized input range to the structural writer at the frame seam."""
if __package__:
    from .frames import methods,init,expect,early,returned,arrow
    from .viewport import checked,unique,walk
else:
    from frames import methods,init,expect,early,returned,arrow
    from viewport import checked,unique,walk


def extract_append():
    m=methods("editor/editor.h","Editor",{"writeTableInput":1,"writeFrame":2,"describeBodyInput":1})
    m.update(methods("document/markdownblocks.h","Markdown::BlockWriter",{"beforeFirstTable":1,"tablePrefix":2}))
    return verify(m)


def verify(m):
    gate,write=m["describeBodyInput"][13]["inner"]
    expect(gate,("&&",("!",("writing.operator bool",)),("!",arrow("gap","removed"))))
    expect(write,("operator=","writing",("this.writeTableInput",("operator*","gap"))))
    doc,end,begin,skip,take,guard,first,gate,tail,shared,loop,at,done=m["writeTableInput"]
    expect(init(doc,"doc"),("this.page.document",))
    expect(init(end,"stop"),("+","g.start","g.length"))
    expect(init(begin,"opening"),"g.start")
    expect(skip["inner"][0],("&&",("<","opening","stop"),("operator==",("doc.characterAt","opening"),
                              "ParagraphSeparator")))
    expect(skip["inner"][1],("++","opening"))
    inner=("+","opening","1")
    expect(take["inner"][0],("&&",("<",inner,"stop"),
                    ("operator==",("doc.characterAt","opening"),("construct","QChar","64976"))))
    table,use=take["inner"][1]["inner"]
    expect(init(table,"frame"),((("construct","QTextCursor",("doc.findBlock",inner)),"currentTable"),))
    checked(early(use,("this.writeFrame","g","frame"))==("&&","frame",("==",("frame.firstPosition",),inner)),
            "actual opening edge")
    none=("defaultValue","std::optional<Written>")
    eof=("-",("doc.characterCount",),"1")
    total=("this.bodyBaseline.visible.text.size",)
    checked(early(guard,none)==("||",("||",("||",("||",("<=","g.start","0"),
       ("!=","g.before",total)),("!=","stop",eof)),("operator!=",("doc.characterAt",("-","g.start","1")),
       ("construct","QChar","64977"))),("<",("this.bodyOwners.terminal",),"0")),"saved closing edge")
    expect(init(first,"first"),("doc.findBlock","g.start"))
    checked(early(gate,none)==("!=",("first.position",),"g.start"),"whole suffix")
    expect(init(tail,"suffix"),("writeAfterTable","first",("doc.lastBlock",),"this.page.pureMarkdown"))
    expect(init(shared,"shared"),"0")
    size=("this.markdown.size",)
    expect(loop["inner"][0],("&&",("&&",("&&",("<","shared",("suffix.size",)),("<","shared",size)),
           ("operator==",("operator[]","suffix","shared"),"10")),
           ("operator==",("this.markdown.at",("-",("-",size,"1"),"shared")),"10")))
    expect(loop["inner"][1],("++","shared"))
    expect(init(at,"at"),("construct","int",size))
    def only_insert(value):
        return ("construct","Written",("fields","g.before","0","g.length","at","at",value,
                                       *("fieldDefault",)*4,("defaultValue","std::shared_ptr<const Boundary>")))
    returned(done,only_insert(("suffix.mid","shared","default")))
    f=m["writeFrame"]
    expect(init(f[0],"opening"),("-",("grid.firstPosition",),"1"))
    expect(init(f[1],"closing"),("grid.lastPosition",))
    expect(init(f[2],"stop"),("+","g.start","g.length"))
    checked(early(f[3],none)==("||",("<","opening","g.start"),(">=","closing","stop")),"frame contained")
    expect(f[13]["inner"][0],("<",("+","closing","1"),"stop"))
    bound,first,make,space,publish=f[13]["inner"][1]["inner"]
    checked(early(bound,none)==("||",("!=","stop",eof),("!=","g.before",total)),"owned terminal range")
    expect(init(first,"first"),((("grid.firstCursorPosition",),"block"),))
    expect(init(make,"sequence"),("writeBlocks","first",("doc.lastBlock",),"this.page.pureMarkdown","default"))
    expect(space,("sequence.prepend",("rect","leading","10")))
    returned(publish,only_insert(("move","sequence")))
    returned(unique(m["beforeFirstTable"]),("if",(">","count","1"),("+","count","1"),"0"))
    return program


program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender.
Definition firstTablePadding count := if Nat.ltb 1 count then count+1 else 0.
Fixpoint opening start (s:Text) :=
  match s with []=>None | x::rest=>
    if Nat.eqb x 8233 then opening (S start) rest else
    if andb (Nat.eqb x 64976) (Nat.ltb 0 (length rest)) then Some start else None end.
Definition fullFrame start stop first closing :=
  andb (Nat.leb start first) (Nat.ltb closing stop).
Fixpoint commonLF (reversed suffix:Text) :=
  match reversed,suffix with 10::xs,10::ys=>S (commonLF xs ys) | _,_=>0 end.
Definition appendFrame old value := splice old (length old) 0 value.
"""
