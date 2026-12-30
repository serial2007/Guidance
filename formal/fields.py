"""Import the table repair writer, rather than assuming a safe input."""
if __package__:
    from .frames import methods, checked, init, returned, expect
    from .viewport import walk, ROOT
else:
    from frames import methods, checked, init, returned, expect
    from viewport import walk, ROOT


def extract_field(translate_header):
    m=methods("document/repairfield.h","Markdown::RepairField",{"encode":1,"decode":1})
    for name in ("encode","decode"):
        result,reserve,loop,answer=m[name]
        expect(init(result,"result"),("defaultValue","QString"))
        expect(reserve,("result.reserve",("value.size",)))
        first,_,more,inc,b=loop["inner"]
        expect(init(first,"i"),"0")
        expect(more,("<","i",("value.size",)))
        expect(inc,("++","i"))
        char,has,look,cond,append=b["inner"]
        expect(init(char,"c"),("value.at","i"))
        expect(init(has,"more"),("<",("+","i","1"),("value.size",)))
        expect(init(look,"next"),("if","more",((("value.at",("+","i","1")),"unicode"),),"0"))
        test,emit=cond["inner"]
        expect(test,("quote" if name=="encode" else "unquote",("c.unicode",),"more","next"))
        if name=="encode":
            expect(emit,("operator+=","result","92"))
            line,marker,plain=append["inner"]
            expect(line,("operator==","c","10"))
            op,target,value=marker["inner"]
            expect(op,"operator+=")
            expect(target,"result")
            checked([x["value"] for x in walk(value) if x["kind"]=="StringLiteral"]==['u"&#x2029;"'],
                    "physical paragraph marker")
            expect(plain,("operator+=","result","c"))
        else:
            expect(emit,("++","i"))
            expect(append,("operator+=","result",("value.at","i")))
        returned(answer,"result")
    return translate_header(ROOT/"src/document/fieldkernel.h","FieldKernel")+"""
From Corelib Require Import Lists.ListDef.
Require Import EditRender.
Definition paragraph:Text:=38::35::120::50::48::50::57::59::[].
Definition more (s:Text):=match s with []=>false | _=>true end.
Definition following (s:Text):=match s with []=>0 | x::_=>x end.
Fixpoint encode s:Text :=
  match s with
  | []=>[]
  | x::xs=>
     (if quote x (more xs) (following xs) then [92] else [])++
     (if Nat.eqb x LF then paragraph else [x])++encode xs
  end.
Fixpoint decode s:Text :=
  match s with
  | []=>[]
  | x::xs=>match xs with
    | []=>[x]
    | c::tail=>if unquote x true c then c::decode tail else x::decode xs end
  end.
"""
