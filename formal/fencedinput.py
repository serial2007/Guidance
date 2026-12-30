"""Extract the ordered concatenations of the C++ fence writer, including LF.
Changing the result expression changes the generated term, even if the
changed expression remains type-correct C++.
"""
if __package__:
    from .frames import methods, expect, init
    from .viewport import checked, expr, strip
else:
    from frames import methods, expect, init
    from viewport import checked, expr, strip


def extract_fence_writer():
    start, scan, edge, end = methods("document/rawcode.h", "RawCode::FencedUnit", {"encode":3})["encode"]
    expect(init(start, "width", "qint64"), "3")
    checked(scan["kind"]=="CXXForRangeStmt", "scan physical rows")
    expect(scan["inner"][1]["inner"][0]["inner"][-1],
           ((("construct","QStringView","body"),"tokenize"),"10"))
    expect(scan["inner"][-1],("=","width",((("read","line"),"enclosingWidth"),"tilde","width")))
    ctor = strip(edge["inner"][0]["inner"][-1])
    checked(ctor["kind"]=="CXXConstructExpr" and list(map(expr,ctor["inner"]))==
            ["width",("if","tilde","126","96")], "use the measured width for both edges")
    checked(end["kind"]=="ReturnStmt","one result")
    def term(ast):
        if isinstance(ast,tuple) and ast[0]=="operator+":
            return "("+term(ast[1])+"++"+term(ast[2])+")"
        return {"edge":"edge","body":"body",("languageToken","language"):"token language","10":"[LF]"}[ast]
    return """From Corelib Require Import Lists.ListDef.
Require Import EditRender FenceProgram FenceLexer.
Fixpoint measureWidth tilde width lines :=
 match lines with
 | []=>width
 | x::xs=>measureWidth tilde (enclosingWidth tilde width (readFence x)) xs
 end.
Definition encode (body language:Text) tilde :=
 let edge:=copies (measureWidth tilde 3 (physical body)) (symbol tilde) in
 """+term(expr(end["inner"][0]))+".\n"
