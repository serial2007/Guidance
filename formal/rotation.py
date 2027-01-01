"""Lower metadata framing before the Markdown title encoder. Keep
the accepted numeric token as data and classify physical size observations
before converting them to integers."""
import json
import re
if __package__:
    from .frames import init,expect,early,returned,checked,expr,strip,methods
    from .viewport import editor_declaration,unique,walk,ROOT
else:
    from frames import init,expect,early,returned,checked,expr,strip,methods
    from viewport import editor_declaration,unique,walk,ROOT


def extract_rotation():
    m=methods("document/imagerotation.h","ImageMeta::RotationRecord",
              dict(quote=1,unquote=1,write=3,read=1,usable=2,asset=1))
    m.update(methods("document/markdown.h","ImageMeta::Placement",dict(pixels=1)))
    m["imageAttributes"]=editor_declaration("../document/markdownreader.cpp",
        "Markdown::(anonymous namespace)::imageAttributes","FunctionDecl","imageAttributes",
        definition=True)["inner"][-1]["inner"]
    return lower(m)


def lower(m):
    def string(node):
        return json.loads(unique(n for n in walk(node) if n["kind"]=="StringLiteral")["value"].removeprefix('u'))
    def units(s):
        return '::'.join(map(str,map(ord,s)))+'::[]'
    header=(ROOT/"src/document/imagerotation.h").read_text()
    terms=[json.loads(unique(re.findall(r'static constexpr QStringView '+k+r'=u(".*");',header)))
           for k in ("prefix","caption","original")]
    head=m["imageAttributes"]
    checked(terms[0]==string(head[5]["inner"][0]),"raw byte gate")
    expect(init(head[2],"title"),("attribute","img.title"))
    expect(strip(head[5]["inner"][0])["inner"][1],("rotation.read","title"))
    checked(list(map(expr,head[5]["inner"][1]["inner"]))==[
        ("image.setProperty","Rotation","rotation.angle"),("image.setProperty","Original","rotation.ref"),
        ("image.setProperty","ImageTitle","rotation.title")],"install all three fields")
    returned(m["usable"][0],("&&",("&&",("&&",("isfinite","angle"),("!=","angle","0")),
                             ("<=",("abs","angle"),"360")),("asset","ref")))
    _,encode,out=m["quote"]
    branch=unique(encode["inner"][-1]["inner"])
    cases=[]
    while branch["kind"]=="IfStmt":
        cond,yes,branch=branch["inner"]
        op,c,key=expr(cond)
        checked((op,c)==("operator==","c"),"one input unit")
        cases.append((key,string(yes)))
    expect(branch,("operator+=","result","c"))
    returned(out,"result")
    start,scan,ret=m["unquote"]
    direct,tail,recognize,step=scan["inner"][-1]["inner"]
    expect(direct["inner"][0],("operator!=",("operator[]","text","i"),"37"))
    expect(direct["inner"][1]["inner"][0],("operator+=","result",("operator[]","text",("++","i"))))
    expect(init(tail,"tail"),("text.sliced","i"))
    decoder=[]
    while recognize["kind"]=="IfStmt":
        test,yes,recognize=recognize["inner"]
        expect(strip(test)["inner"][0],"tail.startsWith")
        op,dst,key=expr(yes)
        checked((op,dst)==("operator+=","result"),"decoded field")
        decoder.append((key,string(test)))
    returned(recognize,("fromPercentEncoding",("text.toUtf8",)))
    checked(cases==decoder and all(len(v)==3 for _,v in cases),"three-byte spellings")
    expect(step,("+=","i","3"))
    returned(ret,"result")
    number,retry,prefix,caption,ref=m["write"]
    expect(init(number,"number"),("number","angle","default","default"))
    expect(retry["inner"][0],("!=",("number.toDouble","default"),"angle"))
    expect(retry["inner"][1],("operator=","number",("number","angle","103","max_digits10")))
    expect(init(prefix,"out"),("operator+",("prefix.toString",),"number"))
    expect(caption["inner"][0],("!",("title.isEmpty",)))
    # QStringView::toString copies the same units. Accept only that
    # materialization or the original constant, with the same operands.
    def token(name):
        return (name,(name+".toString",))
    checked(expr(caption["inner"][1]) in
            [("operator+=","out",("operator+",part,("quote","title"))) for part in token("caption")],
            "caption token and quoted title")
    checked(ref["kind"]=="ReturnStmt" and expr(unique(ref["inner"])) in
            [("operator+",("operator+","out",part),("quote","ref")) for part in token("original")],
            "original token and quoted reference")
    r=m["read"]
    checked(early(r[0],False)==("!",("value.startsWith","prefix","default")),"starts with raw prefix")
    expect(init(r[1],"split"),("value.indexOf","59",("prefix.size",),"default"))
    checked(early(r[2],False)==("<","split","0"),"must have end of number")
    expect(init(r[4],"degrees"),((("value.sliced",("prefix.size",),("-","split",("prefix.size",))),"toDouble"),("&","ok")))
    checked(early(r[5],False)==("!","ok"),"parsed finite decimal")
    expect(init(r[6],"rest"),("value.sliced","split"))
    title,parse=r[8]["inner"]
    expect(title,("rest.startsWith","caption","default"))
    end,fail,copy,skip=parse["inner"]
    expect(init(end,"end"),("rest.indexOf","59",("caption.size",),"default"))
    checked(early(fail,False)==("<","end","0"),"end of title")
    expect(copy,("operator=","text",("unquote",("rest.sliced",("caption.size",),("-","end",("caption.size",))))))
    expect(skip,("operator=","rest",("rest.sliced","end")))
    checked(early(r[9],False)==("!",("rest.startsWith","original","default")),"original required")
    expect(init(r[10],"raw"),("rest.sliced",("original.size",)))
    checked(early(r[11],False)==("raw.contains","59","default"),"last field")
    expect(init(r[12],"name"),("unquote","raw"))
    checked(early(r[13],False)==("!",("usable","degrees","name")),"angle and asset")
    checked(list(map(expr,r[14:17]))==[("operator=","this.title","text"),("operator=","this.ref","name"),
                                     ("=","this.angle","degrees")],"atomic parse")
    returned(r[17],True)
    reject,cap,integral,rounded=m["pixels"]
    checked(early(reject,"0")==("||",("!",("isfinite","value")),("<=","value","0")),"invalid observation")
    threshold=strip(cap["inner"][0])
    checked(threshold["opcode"]==">=" and float(threshold["inner"][-1]["value"])==8192,"saturate")
    expect(threshold["inner"][0],"value")
    returned(cap["inner"][1],"8192")
    cast=init(integral,"integral")
    checked(cast["kind"]=="CXXStaticCastExpr" and cast["type"]["qualType"]=="int","truncate only in range")
    expect(unique(cast["inner"]),"value")
    fn,part,cmp=unique(n for n in walk(rounded) if n.get("kind")=="CallExpr")["inner"]
    expect(fn,"rounded")
    expect(part,"integral")
    checked(cmp["opcode"]==">=" and cmp["inner"][1]["opcode"]=="+" and
            float(cmp["inner"][1]["inner"][1]["value"])==0.5,"exact half pixel threshold")
    expect(cmp["inner"][0],"value")
    expect(cmp["inner"][1]["inner"][0],"integral")
    emit='\n'.join(f' if Nat.eqb c {k} then {units(v)} else' for k,v in cases)
    inverse='\n'.join(f' | S k,{units(v)[:-2]}t=>{k}::unquote k t' for k,v in decoder)
    return program % (*map(units,terms),emit,inverse)


program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender InlineProgram SourceLex ImageLabelProgram.
Definition prefix : Text:=%s.
Definition caption : Text:=%s.
Definition original : Text:=%s.
Definition spell (c:nat):Text:=
%s
 [c].
Definition quote := flat_map spell.
Fixpoint unquote fuel s:Text:=match fuel,s with
 | 0,_=>[] | _,[]=>[]
%s
 | S k,c::t=>c::unquote k t end.
Definition decode s:=unquote (length s) s.
Definition record number title ref:=
 prefix++number++(if isEmpty title then [] else caption++quote title)++original++quote ref.
Definition splitField s :=(prefixWhile (fun c=>negb (Nat.eqb c 59)) s,dropWhile (fun c=>negb (Nat.eqb c 59)) s).
Definition parseFields s:=
 match stripStart prefix s with None=>None | Some head=>
 let '(number,fields):=splitField head in
 let '(title,last):=match stripStart caption fields with
 | None=>([],fields)|Some t=>let '(v,r):=splitField t in (decode v,r) end in
 match stripStart original last with None=>None | Some raw=>
 if any (Nat.eqb 59) raw then None else Some (number,title,decode raw) end end.
Inductive Observation:=Invalid | Positive (integral:nat) (upperHalf:bool).
Definition pixels observed:=match observed with
 | Invalid=>0 | Positive n half=>if Nat.leb 8192 n then 8192 else rounded n half end.
"""
