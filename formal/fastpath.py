"""The scan bypasses only depend on the actual sequence at that stage."""
import json
if __package__:
    from .frames import methods,expect,init,returned,early
    from .viewport import editor_declaration,expr,strip,unique,walk,checked
else:
    from frames import methods,expect,init,returned,early
    from viewport import editor_declaration,expr,strip,unique,walk,checked


def none_of(node,text,predicate):
    gate=strip(node["inner"][0])
    method,first,last,body=gate["inner"]
    expect(method,"none_of")
    expect(first,(text+".cbegin",))
    expect(last,(text+".cend",))
    fn=unique(n for n in walk(body) if n.get("kind")=="LambdaExpr")
    returned(unique(fn["inner"][-1]["inner"]),(predicate,("c.unicode",)))


def check_damage(nodes):
    predicate=init(nodes[1],"candidate")
    returned(unique(predicate["inner"][-1]["inner"]),("mayDamage",("c.unicode",)))
    checked(early(nodes[2],("defaultValue","QList<SourceLines::Range>"))==
           ("none_of",("source.cbegin",),("source.cend",),"candidate"),"no structural marker")


def checks(damage,math):
    guard,data,result=damage
    none_of(guard,"text","mayDamage")
    value=strip(guard["inner"][1]["inner"][0])
    checked(value.get("type",{}).get("qualType")=="QBitArray","damage bitmap")
    ctor=unique(n for n in walk(value) if n.get("kind")=="CXXConstructExpr" and n["type"].get("qualType")=="QBitArray")
    checked(list(map(expr,ctor["inner"]))==[("+",("text.count","10","default"),"1"),"default"],"entire row range")
    expect(init(data,"bytes"),("encode",("cjkInlineBoundaries",("text.toString",))))
    disjunction=strip(unique(math)["inner"][0])
    literal=[]
    for _ in range(2):
        checked(disjunction.get("opcode")=="||","opener alternatives")
        disjunction,other=disjunction["inner"]
        method,word,default=strip(other)["inner"]
        expect(method,"source.contains")
        expect(default,"default")
        token,=[json.loads(n["value"]) for n in walk(word) if n.get("kind")=="StringLiteral"]
        checked(len(token)==2 and ord(token[0])==92,"two-unit opener")
        literal.insert(0,ord(token[1]))
        disjunction=strip(disjunction)
    expect(disjunction,("source.contains","36","default"))
    return """From Corelib Require Import Lists.ListDef.
Require Import EditRender InlineProgram SourceLex MathProgram.
Definition skipBytes s:=negb (any hiddenMarker s).
Definition skipDamage s:=negb (any mayDamage s).
Fixpoint mayMath (s:Text) :=
 match s with
 | []=>false
 | c::t=>orb (orb (Nat.eqb c 36)
       (andb (Nat.eqb c 92) (orb (Nat.eqb (peek t) %d) (Nat.eqb (peek t) %d)))) (mayMath t)
 end.
""" % tuple(literal)


def extract_fast():
    def fn(source,ns,name):
        f=editor_declaration("../document/"+source,ns+"::"+name,"FunctionDecl",name,definition=True)
        return f["inner"][-1]["inner"]
    return checks(fn("markdownreader.cpp","Markdown","inlineDamage"),
                  fn("formulasource.h","Formula","mayHaveFormula"))
