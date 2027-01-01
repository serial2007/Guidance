"""Lower ParserBytes' branch tree, postincrement stores and UTF-16 steps.

Unsigned arithmetic in the packet expressions is bounded before emitting
natural-number terms. The packet-width and batch-size proofs are in Rocq.
"""
if __package__:
    from .frames import methods, expect, init, returned
    from .viewport import expr, walk, checked, unique
else:
    from frames import methods, expect, init, returned
    from viewport import expr, walk, checked, unique


def term(x):
    if isinstance(x,str):
        if x in ("c","next"): return x,65535
        if x=="v": return x,1114111
        checked(x.isdigit() and int(x)<2**32,x)
        return x,int(x)
    name,*args=x
    sub=[term(a) for a in args]
    values=[v for v,_ in sub]
    bounds=[m for _,m in sub]
    symbol={"<":"Nat.ltb","<=":"Nat.leb","&&":"andb","||":"orb",
            "+":"Nat.add","*":"Nat.mul","/":"Nat.div","%":"Nat.modulo",
            "high":"high","low":"low","continuation":"continuation","if":"if"}[name]
    if name=="if":
        c,a,b=values
        return f"(if {c} then {a} else {b})", max(bounds[1:])
    limit=1
    if name in ("/","%"):
        checked(isinstance(args[1],str) and args[1].isdigit() and bounds[1]>0,x)
        limit=bounds[0]//bounds[1] if name=="/" else bounds[1]-1
    if name=="+": limit=sum(bounds)
    if name=="*": limit=bounds[0]*bounds[1]
    if name=="continuation": limit=255
    checked(limit<2**32,x)
    return "("+symbol+" "+" ".join(values)+")",limit


def packet(nodes, tail="[]"):
    # Compile appending a byte by prepending to the remaining program.
    for node in reversed(nodes):
        if node["kind"]=="IfStmt":
            gate,yes,no=node["inner"]
            a=packet(yes["inner"],tail)
            b=packet(no["inner"],tail)
            tail=f"(if {term(expr(gate))[0]} then {a} else {b})"
        else:
            op,pointer,(cast,kind,value)=expr(node)
            checked((op,pointer,cast,kind)==("=" ,("*",("++","p")),"construct","char"),"packet byte")
            inc=unique(n for n in walk(node) if n.get("opcode")=="++")
            checked(inc["isPostfix"],"store before increment")
            tail="("+term(value)[0]+"::"+tail+")"
    return tail


def extract_parser_bytes():
    m=methods("document/parserbytes.h","Markdown::ParserBytes",
              dict(high=1,low=1,scalar=2,continuation=1,put=2,encode=1))
    out=["From Corelib Require Import Lists.ListDef.","Require Import EditRender."]
    for name,args,ret in (("high","c","bool"),("low","c","bool"),("scalar","c next","nat"),
                          ("continuation","v","nat")):
        statement=unique(m[name])
        checked(statement["kind"]=="ReturnStmt",name)
        value,bound=term(expr(unique(statement["inner"])))
        if name=="scalar": checked(bound<=1114111,"scalar bound")
        out.append(f"Definition {name} ({args}:nat) : {ret} := {value}.")
    *writes,end=m["put"]
    returned(end,"p")
    out.append("Definition put (v:nat) : Text := "+packet(writes)+".")
    buf,reserve,batch,array,index,outer,finish=m["encode"]
    expect(init(buf,"result"),("defaultValue","QByteArray"))
    expect(reserve,("result.reserve",("input.size",)))
    size=expr(init(batch,"batch"))
    checked(size.isdigit() and 0<int(size)<=65536,"bounded batch")
    var,=array["inner"]
    checked(var["name"]=="base" and var["type"]["qualType"]==f"char[{3*int(size)+1}]","batch capacity")
    expect(init(index,"i"),"0")
    limit,loop=outer["inner"]
    expect(limit,("<","i",("input.size",)))
    stop,start,inner,write=loop["inner"]
    expect(init(stop,"stop"),("+","i",("qMin","batch",("-",("input.size",),"i"))))
    expect(init(start,"out"),"base")
    checked(inner["kind"]==outer["kind"]=="WhileStmt","packet loops")
    expect(inner["inner"][0],("<","i","stop"))
    c,next_,value,consume,move=inner["inner"][1]["inner"]
    expect(init(c,"c"),((("input.at",("++","i")),"unicode"),))
    checked(unique(n for n in walk(c) if n.get("opcode")=="++")["isPostfix"],"consume first unit")
    expect(init(next_,"next"),("if",("<","i",("input.size",)),((("input.at","i"),"unicode"),),"0"))
    expect(init(value,"v"),("scalar","c","next"))
    gate,step=consume["inner"]
    expect(step,("++","i"))
    expect(move,("=","out",("put","out","v")))
    expect(write,("result.append","base",("-","out","base")))
    returned(finish,"result")
    out.append(f"Definition batch := {size}.")
    out.append("Definition pair (c next:nat) := "+term(expr(gate))[0]+".")
    out.append("""
Fixpoint encode (s:Text) : Text :=
 match s with
 | []=>[]
 | c::rest=>match rest with
   | []=>put (scalar c 0)
   | d::tail=>put (scalar c d)++(if pair c d then encode tail else encode rest)
   end
 end.
Fixpoint batchOf n s : Text*Text :=
 match n,s with
 | 0,_|_,[]=>([],s)
 | S k,c::rest=>
   let d:=match rest with []=>0 | q::_=>q end in
   let '(done,leftover):=if pair c d then batchOf (Nat.pred k) (skipn 1 rest)
                         else batchOf k rest in
   (put (scalar c d)++done,leftover)
 end.
""")
    return "\n".join(out)
