"""Lower face resolution and the two text-to-math escapes, before glyph lookup."""
if __package__:
    from .frames import methods, init, checked, returned, expect, expr, strip
    from .viewport import walk
else:
    from frames import methods, init, checked, returned, expect, expr, strip
    from viewport import walk


def body(m):
    returned(m["resolvedFace"][0],("construct","int",("resolve",(">=","this.face","0"),
             ("if",("<","this.face","0"),"0","this.face"),"variable","Normal","Italic")))
    expect(init(m["atom"][-3],"letter"),("isLetter","code"))
    expect(init(m["atom"][-2],"face"),("style.resolvedFace","letter"))
    returned(m["atom"][-1],("glyph","code","face","default"))
    s=m["parseText"]
    expect(s[4]["inner"][0],("<","textFace","0"))
    expect(s[4]["inner"][1],("=","textFace",("style.resolvedFace",False)))
    nodes=[x for v in s for x in walk(v)]
    escapes=[]
    for n in nodes:
        if n.get("kind")=="BinaryOperator" and n.get("opcode")=="=":
            lhs=strip(n["inner"][0])
            checked(lhs.get("name")!="face" and lhs.get("referencedDecl",{}).get("name")!="style",
                    "text style may not overwrite the math alphabet")
        if n.get("kind")!="CXXMemberCallExpr":
            continue
        fn,*args=n["inner"]
        if strip(fn).get("name")=="subparse":
            expect(args[1],"style")
            escapes.extend(x["value"] for x in walk(args[0]) if x.get("kind")=="StringLiteral")
    checked(escapes==['u"$"',r'u"\\)"'],"text math delimiters")
    def resolved(name):
        return [expr(n) for root in m[name] for n in walk(root)
                if n.get("kind")=="CXXMemberCallExpr" and strip(n["inner"][0]).get("name")=="resolvedFace"]
    checked(resolved("command")==[("style.resolvedFace",True)] and
            resolved("sequence")==[("style.resolvedFace",False)],"symbol variant and numeric run")
    return """
Definition faceOf (forced:option nat) variable roman italic :=
 match forced with
 | Some f=>resolve true f variable roman italic
 | None=>resolve false 0 variable roman italic end.
Record TextScope := scope { mathFace:option nat; textFace:nat }.
Definition enter math requested roman italic :=
 scope math (match requested with Some t=>t | None=>faceOf math false roman italic end).
Definition textChange state f := scope (mathFace state) f.
Definition embedded state variable roman italic :=
 faceOf (mathFace state) variable roman italic.
"""


def extract(translate,path):
    ns="Formula::TeX::Layout::"
    m=methods("document/texlayout_p.h",ns+"Style",{"resolvedFace":1})
    m.update(methods("document/texparser.cpp",ns+"Parser",{"atom":1,"sequence":2}))
    m.update(methods("document/texextensions.cpp",ns+"Parser",{"parseText":3,"command":3}))
    return translate(path,"TexFaceKernel")+body(m)
