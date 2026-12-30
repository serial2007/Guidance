"""Check the origin of table margins, including cache-hit decisions.

Qt supplies the block and frame observations. A partial copy may only
consume the classification computed before the source table was cut.
"""
if __package__:
    from .frames import methods, init, expect, returned, arrow
    from .viewport import checked, expr, strip, unique, walk
else:
    from frames import methods, init, expect, returned, arrow
    from viewport import checked, expr, strip, unique, walk


def verify_placement(context, leaf, page, flow):
    def strings(node):
        return [v["value"] for v in walk(node) if v.get("kind")=="StringLiteral"]
    doc,left,right,decision=context["read"]
    expect(init(doc,"doc"),("table.document",))
    expect(init(left,"before"),("doc.findBlock",("-",("table.firstPosition",),"1")))
    expect(init(right,"after"),("doc.findBlock",("+",("table.lastPosition",),"1")))
    fn,paragraph,leftBody,before,rightBody,after=strip(unique(decision["inner"]))["inner"]
    expect(leftBody,("bodyLine","before"))
    expect(rightBody,("bodyLine","after"))
    expect(fn,"standaloneTable")
    checked(strings(paragraph)==['"guidanceParagraphBefore"'] and
            [n["name"] for n in walk(paragraph) if n.get("kind")=="MemberExpr"]==["toBool","property"],
            "source paragraph flag")
    for node,name in [(before,"before"),(after,"after")]:
        expect(node,(((((name+".text",),"trimmed"),),"isEmpty"),))
    value,save,entry=context["project"]
    expect(init(value,"value"),("read","table"))
    prop,key,stored=strip(save)["inner"]
    expect(prop,"slice.setProperty")
    expect(stored,"value")
    returned(entry,("fields",("table.objectIndex",),"value"))
    flag,use=context["resolve"]
    checked(strings(key)==strings(flag)==['"guidanceStandaloneFrame"'],"immutable slice placement")
    expect(strip(init(flag,"value"))["inner"][0],"table.property")
    returned(use,("if",("value.isValid",),("value.toBool",),("read","table")))
    lookup,reuse=context["current"]
    expect(init(lookup,"table"),("qobject_cast",("source.object","this.owner")))
    returned(reuse,("reuseTable",("!=","table","nullptr"),"this.standalone",("&&","table",("read","table"))))
    append=leaf["appendGrid"]
    expect(append[-4],("grid.setFormat",("table.format",)))
    expect(append[-3],("this.placements.append",("project","table","grid")))
    style,choose=page["centerTable"]
    expect(init(style,"f"),("table.format",))
    returned(choose,("tableCenter",("==",("f.position",),"InFlow"),
        ("autoCenter","this.centerObjects","this.pureMarkdown",("f.hasProperty","BlockAlignment")),
        ("resolve","table")))
    centered=unique(n for n in walk(page["fitColumnWidths"][-1])
                    if n.get("kind")=="VarDecl" and n["name"]=="centered")
    expect(unique(centered["inner"]),("this.centerTable","table"))
    admit,expire=flow["ensure"][1]["inner"][-1]["inner"]
    expect(admit["inner"][0],("||",("!",arrow("leaf","frames")),
        ("&&",("||",("!",("this.style.columnEpoch.operator bool",)),
                    ("==",arrow("leaf","columnsAtBuild"),("operator()","this.style.columnEpoch"))),
         (arrow("leaf","matchesTables"),("this.source.operator const QTextDocument *",)))))
    returned(admit["inner"][1],("leaf.get",))
    expect(expire,("this.cache.mark",("fields","i",("+","i","1")),"Layout"))
    return """Require Import Kernel RenderPolicy.
Definition classifyTable paragraph leftBody before rightBody after :=
  standaloneTable paragraph leftBody before rightBody after.
Definition alignTable inFlow enabled markdown authored isolated :=
  tableCenter inFlow (center enabled markdown authored) isolated.
Definition reuseProjection (epoch present prior current:bool) :=
  andb epoch (reuseTable present prior current).
"""


def extract_placement():
    def read(namespace, signatures):
        return methods("editor/editor.h",namespace,signatures)
    return verify_placement(
        read("Rendering::TablePlacement",{"read":1,"project":2,"current":1,"resolve":1}),
        read("Rendering::FlowLeaf",{"appendGrid":6}),
        read("WritingPage",{"centerTable":1,"fitColumnWidths":7}),
        read("Rendering::ViewportFlow",{"ensure":2}))
