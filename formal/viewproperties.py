"""Lower the range of document view settings and its two Qt operations."""
import json
if __package__:
    from .frames import methods, checked, returned, expect, early, expr, strip
    from .viewport import editor_declaration, ROOT
else:
    from frames import methods, checked, returned, expect, early, expr, strip
    from viewport import editor_declaration, ROOT


def extract_view_properties():
    src = "document/viewproperties.h"
    data = (ROOT/"src"/src).read_bytes()
    def declaration(name):
        return editor_declaration("../"+src, name, "VarDecl", name.split("::")[-1])
    keys = declaration("DocumentViewProperties::keys")["inner"][-1]
    fields = []
    for item in keys["inner"]:
        ref = strip(item)
        checked(ref["kind"] == "DeclRefExpr", "nonconstant view key")
        key = ref["range"]
        a,b = key["begin"], key["end"]
        spelling = data[a["offset"]:b["offset"]+b["tokLen"]].decode()
        if "::" not in spelling:
            spelling = "DocumentViewProperties::"+spelling
        value, = declaration(spelling)["inner"]
        checked(value["kind"] == "StringLiteral", "computed view key")
        raw = json.loads(value["value"])
        checked(raw.isascii() and raw and "\0" not in raw, "invalid QObject property")
        fields.append(raw)
    checked(fields and len(fields)==len(set(fields)), "empty or aliased view keys")
    m = methods(src, "DocumentViewProperties", dict(copy=2, same=2))
    def loop(stmt):
        checked(stmt["kind"]=="CXXForRangeStmt", "whole property range")
        parts=stmt["inner"]
        expect(parts[1]["inner"][0]["inner"][0],"keys")
        checked(parts[-2]["inner"][0]["name"]=="key", "iteration variable")
        return parts[-1]
    write, = m["copy"]
    expect(loop(write), ("target.setProperty","key",("source.property","key")))
    compare, ok = m["same"]
    checked(early(loop(compare),False)==("operator!=",("source.property","key"),
                                        ("target.property","key")), "mismatched view read")
    returned(ok,True)
    copy = methods("document/documentcopy.cpp",
        "Markdown::(anonymous namespace)::DocumentCopy",dict(copy=2))["copy"]
    calls = [expr(s) for s in copy if s["kind"]=="CallExpr"]
    checked(calls.count(("copy","source",("result.get",)))==1, "document copy target")
    returned(copy[-1],"result")
    literals = ["("+"::".join(map(str,raw.encode()))+"::[])" for raw in fields]
    return """From Corelib Require Import Lists.ListDef.
Require Import EditRender OwnerPath.
Definition keys:list Text:=
  """ + "::\n  ".join(literals) + """::[].
Definition Bag:=list (Text*option Text).
Fixpoint read (k:Text) (doc:Bag) :=
 match doc with
 | []=>None
 | (name,v)::t=>if equal k name then v else read k t end.
Fixpoint write (ks:list Text) (source target:Bag):Bag:=
 match ks with
 | []=>target
 | k::t=>write t source ((k,read k source)::target) end.
Definition values doc:=map (fun k=>read k doc) keys.
Definition equality (a b:option Text):{a=b}+{a<>b}.
Proof. repeat decide equality. Defined.
Fixpoint compare ks source target:=
 match ks with
 | []=>true
 | k::t=>if equality (read k source) (read k target)
         then compare t source target else false end.
"""
