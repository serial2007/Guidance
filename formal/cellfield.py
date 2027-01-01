"""Share whole-field completion and the exact horizontal padding reader."""
if __package__:
    from .frames import methods, checked, expr, expect, returned, strip, init
    from .viewport import editor_declaration, walk, unique
else:
    from frames import methods, checked, expr, expect, returned, strip, init
    from viewport import editor_declaration, walk, unique


def extract_cell_field():
    m=methods("document/markdowntable.h","Markdown::CellField",dict(append=4,protect=2,finish=2))
    m.update(methods("editor/editor.h","Logical::EditedBlocks",dict(retainGrid=3)))
    m.update(methods("editor/editor.h","Editor",dict(publishTableFormats=1)))
    for file,ns,name in [("sourceformat.h","SourceFormat","cellValue"),
                         ("sourceformat.cpp","SourceFormat::(anonymous namespace)","row"),
                         ("sourceformat.h","SourceFormat","tableTaskPrefix")]:
        m[name]=editor_declaration("../document/"+file,ns+"::"+name,
                  "FunctionDecl",name,definition=True)["inner"][-1]["inner"]
    return lower(m)


def lower(m):
    prefix,send=m["append"]
    expect(prefix["inner"][0],("&&","whole",("block.textList",)))
    start,chop,keep=prefix["inner"][1]["inner"]
    expect(init(start,"prefix"),("listPrefix","block","default","default"))
    expect(chop["inner"][0],("&&",("==",("block.length",),"1"),("prefix.endsWith","32","default")))
    expect(chop["inner"][1],("prefix.chop","1"))
    expect(keep,("operator+=","field","prefix"))
    expect(send,("operator+=","field","text"))
    unit,replace=m["protect"]
    expect(init(unit,"ch"),("field.at","at"))
    expect(replace["inner"][0],("ch.isSpace",))
    target,pos,width,value=strip(replace["inner"][1])["inner"]
    checked(list(map(expr,(target,pos,width)))==["field.replace","at","1"],"one edge")
    plus,left,end=strip(value)["inner"]
    add,begin,digits=strip(left)["inner"]
    checked([expr(plus),expr(add),expr(digits)]==["operator+","operator+",("digits",("ch.unicode",))],
            "decimal entity of the original code unit")
    checked([strip(begin)["value"],strip(end)["value"]]==['"&#"','";"'],"decimal delimiters")
    task,right,left=m["finish"]
    expect(task["inner"][0],("&&",("!",("first.textList",)),("tableTaskPrefix","field")))
    operation,at,count,quote=strip(task["inner"][1])["inner"]
    expect(operation,"field.replace")
    expect(at,("field.indexOf","91","default","default"))
    expect(count,"1")
    checked([n["value"] for n in walk(quote) if n.get("kind")=="StringLiteral"]==['"&#91;"'],
            "quote literal checkbox")
    expect(right["inner"][0],(">",("field.size",),"1"))
    expect(right["inner"][1],("protect","field",("-",("field.size",),"1")))
    expect(left["inner"][0],("!",("field.isEmpty",)))
    expect(left["inner"][1],("protect","field","0"))
    pair,trim,ret=m["cellValue"]
    fields=pair["inner"][0]["inner"]
    expect(fields[0],"range")
    checked([x["name"] for x in fields[1:]]==["left","right"],"cell endpoints")
    expect(trim,("trimCellPadding","line","left","right"))
    returned(ret,((("line.sliced","left",("-","right","left")),"toString"),))
    _,loop,done=m["row"]
    expect(loop["inner"][1]["inner"][0]["inner"][-1],("tableCells","line","expected"))
    expect(loop["inner"][-1],("cells.append",("cellValue","line","range")))
    returned(done,"cells")
    for fn,terms in [("retainGrid",[(("before.at","r"),("a.at","c")),(("after.at","r"),("b.at","c"))]),
                     ("publishTableFormats",[("previous",("operator[]","from","col")),
                                             ("next",("operator[]","to","col"))])]:
        for key,(source,range_) in zip(("left","right"),terms):
            value=unique(x for node in m[fn] for x in walk(node) if
                         x.get("kind")=="VarDecl" and x.get("name")==key)
            expect(value["inner"][-1],("cellValue",source,range_))
    bullet,at,shape,mark,letter,full,end=m["tableTaskPrefix"]
    size=("field.size",)
    def eq(i,n):
        return ("operator==",("operator[]","field",i),str(n))
    expect(init(bullet,"bullet"),("&&",("&&",(">=",size,"5"),eq("0",45)),eq("1",32)))
    expect(init(at,"at"),("if","bullet","2","0"))
    for item in (shape,letter):
        returned(item["inner"][1],"0")
    expect(shape["inner"][0],("||",("||",("<",size,("+","at","3")),
           ("operator!=",("operator[]","field","at"),"91")),
           ("operator!=",("operator[]","field",("+","at","2")),"93")))
    expect(init(mark,"mark"),("operator[]","field",("+","at","1")))
    expect(letter["inner"][0],("&&",("&&",("operator!=","mark","120"),
           ("operator!=","mark","88")),("operator!=","mark","32")))
    expect(full["inner"][0],("==",size,("+","at","3")))
    returned(full["inner"][1],("+","at","3"))
    returned(end,("if",("&&","bullet",eq(("+","at","3"),32)),("+","at","4"),"0"))
    return PROGRAM


PROGRAM = """
From Corelib Require Import Lists.ListDef.
Require Import EditRender SourceLex ParagraphProgram GridScanProgram.
Definition withoutPadding := trimmedField.
Definition runPrefix whole listed (empty:bool) prefix :=
 if andb whole listed then
   if empty then
     match reverseText prefix with
     | c::rest=>if Nat.eqb c 32 then reverseText rest else prefix
     | []=>prefix end
   else prefix
 else [].
Definition append field whole listed empty prefix text :=
 field++runPrefix whole listed empty prefix++text.
Definition protected c:=if white c then edgeEntity c else [c].
Definition finishEdges s :=
 match s with
 | []=>[]
 | c::tail=>protected c++
   match reverseText tail with []=>[] | z::rest=>reverseText rest++protected z end
 end.
Definition checkedMark c:=orb (Nat.eqb c 120) (orb (Nat.eqb c 88) (Nat.eqb c 32)).
Definition leadingBullet a b:=andb (Nat.eqb a 45) (Nat.eqb b 32).
Definition taskBody a m z:=andb (andb (Nat.eqb a 91) (checkedMark m)) (Nat.eqb z 93).
Definition task s:=
 match s with
 | a::b::c::[]=>taskBody a b c
 | a::b::c::m::z::t=>andb (leadingBullet a b)
                         (andb (taskBody c m z) (match t with []=>true|d::_=>Nat.eqb d 32 end))
 | _=>false end.
Definition distinguish listed s:=
 if andb (negb listed) (task s) then
   match s with
   | a::b::c::[]=>edgeEntity 91++b::c::[]
   | a::b::c::t=>a::b::edgeEntity 91++t
   | _=>s end
 else s.
Definition finish listed s:=finishEdges (distinguish listed s).
"""
