"""Inline ownership after MD4C has recognized spans.

External lexer events (including byte pointers, whitespace classes and
the fact that a link definition produced no visible text) are observations.
Check the actual C++ consumers of those events, rather than assuming that
a per-line parser has independently recovered all the same spans.
"""
import json
import re
if __package__:
    from .fastpath import none_of
    from .frames import methods, expect, init, early, returned
    from .viewport import editor_declaration, walk, expr, checked, unique, strip, ROOT
else:
    from fastpath import none_of
    from frames import methods, expect, init, early, returned
    from viewport import editor_declaration, walk, expr, checked, unique, strip, ROOT


def literals(node):
    return [n["value"] for n in walk(node) if n.get("kind") == "StringLiteral"]


def check_span(m):
    enter, leave, close, update, text = (next(t for t in walk(row) if t.get("kind") == "LambdaExpr")
                                  for row in m["InlineRows"][4:9])
    expect(m["InlineRows"][3], ("=", "parser.flags", "readerFlags"))
    for event,value in ((enter,True),(leave,False)):
        call,done=event["inner"][-1]["inner"]
        checked(call["inner"][0]["name"]=="blockEdge","delimit the outer list")
        expect(call["inner"][1],"kind")
        expect(call["inner"][2],value)
        returned(done,"0")
    expect(m["InlineRows"][9]["inner"][0],("||",(">",("this.bytes.size",),("max",)),
           ("md_parse",("this.bytes.data",),("construct","MD_SIZE",("this.bytes.size",)),("&","parser"),"this")))
    for event,op in ((close,"append"),(update,"removeLast")):
        _,branch,done=event["inner"][-1]["inner"]
        expect(branch["inner"][0],("opaque","kind"))
        step=branch["inner"][1]
        checked([n.get("name") for n in walk(step) if n.get("kind")=="MemberExpr"]==[op,"isolated"],
                "opaque scopes must enter and leave in LIFO order")
        returned(done,"0")
    body,done=text["inner"][-1]["inner"]
    checked([x["referencedDecl"]["name"] for x in walk(body) if x.get("kind")=="DeclRefExpr"]
            ==["self","kind","p","n"],"original text address and count")
    returned(done,"0")
    # No block (list, quote, table) may push a paired inline endpoint.
    checked(not any(n.get("name")=="active" for n in walk(enter)), "block in inline stack")
    checked([n.get("name") for n in walk(close["inner"][-1]["inner"][0])
             if n.get("kind")=="MemberExpr"]==["append","active"], "open span")
    checked(any(n.get("name")=="close" for n in walk(update["inner"][-1]["inner"][0])), "close span")
    checked(any(n.get("name")=="text" for n in walk(text["inner"][-1]["inner"][0])), "text event")

    guarded, = m["include"]
    condition, actions = guarded["inner"]
    expect(condition,("!",("this.active.isEmpty",)))
    owner, start, finish = actions["inner"]
    expect(init(owner,"p"),("this.active.last",))
    checked(list(map(expr,start["inner"]))==[("<","p.first","0"),("=","p.first","s.first")],
            "first observed row")
    expect(finish,("=","p.last","s.last"))
    take, skip, pair, merge = m["close"]
    expect(init(take,"s"),("this.active.takeLast",))
    checked(early(skip,None)==("<","s.first","0"), "empty span")
    checked(list(map(expr,pair["inner"]))==[("<","s.first","s.last"),("this.spans.append","s")],
            "multi-row only")
    expect(merge,("this.include","s"))
    _, scan, shift, result = m["damage"]
    row, label = scan["inner"][-1]["inner"]
    expect(init(row,"r"),("this.rows.at","i"))
    expect(label,("result.setBit","i",("unfinishedLabel","r.unresolved","r.fault")))
    expect(shift["inner"][1]["inner"][0]["inner"][-1],"this.spans")
    expect(shift["inner"][-1],("paired.append",("fields",("+","offset","span.first"),("+","offset","span.last"))))
    returned(result,"result")


def check_damage(m):
    calls=m["text"]
    gate,actions=calls[0]["inner"]
    expect(gate,("||",("==","type","MD_TEXT_BR"),("==","type","MD_TEXT_SOFTBR")))
    previous,emit,opaque,stop=actions["inner"]
    expect(previous["inner"][0],(">=","this.previous","0"))
    mark,soft=previous["inner"][1]["inner"]
    prev=("operator[]","this.rows","this.previous")
    expect(mark,("=",(prev,"lineBreak"),True))
    expect(soft["inner"][0],("==","type","MD_TEXT_SOFTBR"))
    expect(soft["inner"][1],("=",(prev,"soft"),True))
    expect(emit,("=","this.emitted",True))
    expect(opaque,("=","this.opaqueAtBreak",("this.nested",)))
    returned(stop,None)
    checked(early(calls[2],None)==("!",("addressed","offset","count",("this.bytes.size",))),
            "synthetic event has no source address")
    expect(init(calls[3],"point"),("construct","qsizetype","offset"))
    expect(init(calls[6],"target"),("operator[]","this.rows","this.row"))
    checked(early(calls[8],None)==("!",("inRow","target.first","end","point")), "row half-open")
    gate, own = calls[9]["inner"]
    expect(gate,("joinedBreak",("==","type","MD_TEXT_CODE"),("this.nested",),
                 ("syntaxBreak",(">=","this.previous","0"),"this.emitted","this.opaqueAtBreak")))
    expect(own["inner"][-1],("=",(("operator[]","this.rows","i"),"opaqueBreak"),True))
    expect(calls[12],("=","target.ink",True))
    expect(calls[15],("this.include",("fields","this.row","this.row")))
    expect(calls[16],("=","target.past",("qMax","target.past",("qMin","end",("+","point","count")))))
    condition, mark=calls[17]["inner"]
    expect(condition,("&&",("claimed",("==","type","MD_TEXT_CODE"),("this.nested",)),
                      ("!",("this.literalBytes.isEmpty",))))
    first, fill=mark["inner"]
    expect(init(first,"first"),("-","point",("construct","int",("&&",(">","point","target.first"),
            ("==",("operator[]","this.bytes",("-","point","1")),"92")))))
    expect(fill,("this.literalBytes.fill",False,"first",("+","point","count")))
    checked(early(calls[18],None)==("||",("this.quotedEvent","type","point","count","end","target"),("!=","type","MD_TEXT_NORMAL")), "only normal text can open punctuation")
    expect(init(calls[19],"part"),("this.bytes.sliced","point",("qMin",("construct","qsizetype","count"),("-","end","point"))))
    checked(literals(calls[20])==['"]:"'], "empty definition spelling")
    definition=strip(calls[20]["inner"][0])
    right=[]
    for _ in range(4):
        checked(definition.get("opcode")=="&&","all five reference conditions")
        a,b=definition["inner"]
        right.append(b)
        definition=strip(a)
    expect(definition,("<=","count",("-","end","point")))
    expect(right[3],("part.startsWith","91"))
    checked([n.get("name") for n in walk(right[2]) if n.get("kind")=="MemberExpr"]==
            ["endsWith","trimmed"], "reference suffix")
    def blank(first,size):
        return (((("this.bytes.sliced",first,size),"trimmed"),),"isEmpty"),
    expect(right[1],blank("target.first",("-","point","target.first")))
    expect(right[0],blank(("+","point","count"),("-",("-","end","point"),"count")))
    expect(calls[20]["inner"][1],("=","target.fault",True))
    expect(calls[21],("target.literal","part"))
    seen, underscores, scan = m["literal"]
    checked(literals(seen)==['"]("','"!["'], "raw link and image delimiters")
    condition, action=seen["inner"]
    checked([n.get("opcode") for n in walk(condition) if n.get("kind")=="BinaryOperator"]==["||"]*3
            and [n["value"] for n in walk(condition) if n.get("kind")=="CharacterLiteral"]==[36,96]
            and [n.get("name") for n in walk(condition) if n.get("kind")=="MemberExpr"]==["contains"]*4,
            "all unmatched literal events")
    expect(action["inner"][0],("=","this.fault",True))
    returned(action["inner"][1],None)
    expect(init(underscores,"underscores"),("part.count","95"))
    _, skip, _, _, _, _, flag = scan["inner"][-1]["inner"]
    expect(skip["inner"][0],("!",("punctuation","c")))
    checked(skip["inner"][1]["kind"]=="ContinueStmt", "non-run")
    expect(flag["inner"][0],("unfinished","c",("-","i","start"),"underscores","left","right"))
    expect(flag["inner"][1],("=","this.fault",True))


def check_definitions(m, transform):
    _, scan, _ = m["continuations"]
    checked(literals(scan)==['u"]:"'], "reference field")
    protect, _, first, flag, _, destination, batch, target=scan["inner"][-1]["inner"]
    expect(protect["inner"][1],("result.setBit","i"))
    expect(init(first,"start"),"i")
    expect(init(flag,"definition"),False)
    col=("operator[]","lines","n")
    expect(init(destination,"past"),("this.targetEnd","lines","start","i"))
    start,_,limit,inc,body=batch["inner"]
    expect(init(start,"n"),"start")
    expect(limit,("<","n","i"))
    expect(inc,("++","n"))
    inside,branch=body["inner"]
    expect(init(inside,"inside"),("&&",("<","n","past"),("||","preparing",("<",("+","n","1"),"past"))))
    condition,mark=branch["inner"]
    expect(condition,("||",(("operator[]","this.rows","n"),"opaqueBreak"),("hiddenDefinition",(("operator[]","this.rows","n"),"ink"),
                      ((((col,"trimmed"),),"isEmpty"),),("||",("&&","preparing","definition"),"inside"))))
    expect(target["inner"][0],("&&","start",("<","start","past")))
    expect(mark,("result.setBit","n"))
    expect(target["inner"][1],("result.setBit",("-","start","1")))
    # A parsed definition must leave the preparation loop before the
    # parser-only hard-break token can be appended to the URL or title.
    def contains(node):
        return any(n.get("referencedDecl",{}).get("name")=="inlineRows" for n in walk(node))
    use = unique(n for n in walk(transform) if n.get("kind")=="CXXOperatorCallExpr" and contains(n))
    op, dest, value=use["inner"]
    expect(op,"operator=")
    expect(dest,"inlineRows")
    method,rows,preparing=strip(value)["inner"]
    expect(preparing,True)
    checked(method.get("name")=="continuations","definition consumer")
    ctor=unique(n for n in walk(method) if n.get("kind")=="CXXConstructExpr" and
                n["type"]["qualType"]=="Markdown::InlineRows")
    checked(list(map(expr,ctor["inner"]))==["bytes","default"],"same parser input")
    expect(rows,"lines")
    branch = unique(n for n in walk(transform) if n.get("kind")=="IfStmt" and contains(n["inner"][0]))
    cond, raw = branch["inner"]
    expect(cond,("&&",("!",("inlineRows.isEmpty",)),("inlineRows.testBit","i")))
    emit, skip=raw["inner"]
    expect(emit,("operator<<","output","line"))
    checked(skip["kind"]=="ContinueStmt","raw row must bypass indentation and break markers")


def check_shield(m):
    copy,cells,bypass,bytes_,scan,unit,loop,result=m["shield"]
    checked(list(map(expr,strip(init(scan,"scan"))["inner"]))==["raw",True],"capture projected bytes")
    none_of(bypass,"syntax","hiddenMarker")
    returned(bypass["inner"][1],"syntax")
    expect(cells["inner"][1]["inner"][0]["inner"][-1],("collect","source"))
    expect(cells["inner"][-1],("fill_n",("+",("syntax.begin",),"cell.start"),("cell.spelling.size",),"120"))
    expect(init(bytes_,"raw"),("encode", "syntax"))
    expect(init(copy,"syntax"),"source")
    expect(init(unit,"unit"),"0")
    start,_,cond,step,body=loop["inner"]
    expect(init(start,"pos"),"0")
    expect(cond,("<","pos",("raw.size",)))
    expect(step,("++","pos"))
    byte,more,patch,bump=body["inner"]
    expect(init(byte,"ch")["inner"][0],("operator[]","raw","pos"))
    expect(more["inner"][0],("==",("&","ch","192"),"128"))
    checked(more["inner"][1]["kind"]=="ContinueStmt","skip UTF-8 continuation byte")
    expect(patch["inner"][0],("&&",("hiddenMarker","ch"),
            ("scan.literalBytes.testBit","pos")))
    expect(patch["inner"][1],("operator=",("operator[]","syntax","unit"),"120"))
    expect(bump,("+=","unit",("if",(">=","ch","240"),"2","1")))
    returned(result,"syntax")
    returned(unique(m["mathSyntax"]),("apply",("move","text")))


def extract_inline_scope(translate_header):
    hd="document/inlinescope.h"
    m=methods(hd,"Markdown::InlineRows",{"damage":2,"continuations":2,"close":0,"include":1,"text":3,
              "InlineRows":2,"shield":1,"mathSyntax":1})
    m.update(methods(hd,"Markdown::InlineRows::Row",{"literal":1}))
    transform=editor_declaration("../document/sourceformat.cpp","SourceFormat::(anonymous namespace)::transform",
                                 "FunctionDecl","transform")
    check_span(m)
    check_damage(m)
    check_definitions(m,transform)
    check_shield(m)
    kernel=translate_header(ROOT/"src/document/inlinekernel.h","InlineKernel")
    return """From Corelib Require Import Lists.ListDef.
Require Import EditRender.
""" + kernel + code_program() + """
Definition Span := (nat*nat)%type.
Definition includeRow (prior:option Span) (s:Span) : option Span :=
  Some (match prior with None=>fst s | Some p=>fst p end,snd s).
Definition closeRow (s:Span) (out:list Span) :=
  if Nat.ltb (fst s) (snd s) then out++[s] else out.
Definition movePair n (s:Span) := (n+fst s,n+snd s).
Definition accepted offset count total rowStart rowEnd :=
  andb (addressed offset count total) (inRow rowStart rowEnd offset).
Definition bracket (u count:nat) :=
  if Nat.eqb u 91 then S count else if Nat.eqb u 93 then Nat.pred count else count.
Definition literalFault u size underscores left right prior :=
  orb prior (andb (punctuation u) (unfinished u size underscores left right)).
Fixpoint rawFault (s:Text) : bool :=
  match s with
  | []=>false
  | x::tail=>
    orb (orb (Nat.eqb x 36) (Nat.eqb x 96))
        (orb (match tail with
              | y::_=>orb (andb (Nat.eqb x 93) (Nat.eqb y 40))
                          (andb (Nat.eqb x 33) (Nat.eqb y 91))
              | []=>false end) (rawFault tail))
  end.
Definition definitionFault (fits startsLabel endsColon leftEmpty rightEmpty:bool) :=
  andb (andb (andb (andb fits startsLabel) endsColon) leftEmpty) rightEmpty.
Definition protectField ink empty colon destination :=
  hiddenDefinition ink empty (orb colon destination).
Definition prepareRow (protected:bool) (original decorated:Text) :=
  if protected then original else decorated.
Definition mathToken c:=orb (Nat.eqb c 36) (Nat.eqb c 92).
Definition syntaxUnit (literal html:bool) (c:nat) :=
  if andb literal (hiddenMarker c) then 120
  else if andb html (mathToken c) then 120 else c.
Definition exposed first pos count slash :=
  (pos-(if andb (Nat.ltb first pos) slash then 1 else 0), pos+count).
Definition byteStep (continuation:bool) (ch:nat) :=
  if continuation then 0 else if Nat.leb 240 ch then 2 else 1.
"""


def check_cells(m, paragraphs):
    guard, stop, init_style, scan, reject=m["separator"]
    expect(init(init_style,"styled"),False)
    missing=("-", "1")
    checked(early(guard,missing)==("||",("!",("field.startsWith","opening","default")),
            ("!",("field.endsWith","closing","default"))),"code owns a complete field")
    expect(init(stop,"stop"),("-",("field.size",),("closing.size",)))
    start,_,cond,step,body=scan["inner"]
    expect(init(start,"i"),("opening.size",))
    expect(cond,("<","i","stop"))
    expect(step,("++","i"))
    ch,quote,test=body["inner"]
    expect(init(ch,"c"),("field.at","i"))
    expect(quote["inner"][0],("operator==","c","34"))
    optional,close,payload,invalid,found=quote["inner"][1]["inner"]
    expect(optional["inner"][0],("&&",("!","styled"),((("field.sliced","i",("-","stop","i")),"startsWith"),"style","default")))
    record,advance,skip=optional["inner"][1]["inner"]
    expect(record,("=","styled",True))
    expect(advance,("+=","i",("-",("style.size",),"1")))
    checked(skip["kind"]=="ContinueStmt","one optional CSS attribute")
    checked(early(close,missing)==("||",(">=",("+","i","1"),"stop"),
            ("operator!=",("field.at",("+","i","1")),"62")),"quote must end a code opening")
    expect(init(payload,"text"),("field.sliced",("+","i","2"),("-",("-","stop","i"),"2")))
    checked(early(invalid,missing)==("||",("text.contains","60","default"),
            ("text.contains","10","default")),"opaque code payload")
    returned(found,"i")
    bad=("operator==","c","60")
    for u in ("62","124","13","10"):
        bad=("||",bad,("operator==","c",u))
    checked(early(test,missing)==bad,"language exclusions")
    returned(reject,missing)
    returned(unique(m["owns"]),(">=",("separator","field"),"0"))
    _,_,index,tables,_=m["collect"]
    expect(init(index,"index"),("blockSources","source"))
    loop=unique(tables["inner"][-1]["inner"])["inner"][-1]["inner"]
    skip,start,line,guard,fields=loop
    expect(skip["inner"][0],("==","row",("+","table.first","1")))
    expect(init(start,"start"),("index.starts.at","row"))
    expect(init(line,"line"),("source.mid","start",("-",("-",("index.starts.at",("+","row","1")),"1"),"start")))
    expect(guard["inner"][0],("!",("line.contains","opening","default")))
    expect(fields["inner"][1]["inner"][0]["inner"][-1],("fields","line","table.columns"))
    skip,field,split,append=fields["inner"][-1]["inner"]
    expect(skip["inner"][0],("!",("part.literal",)))
    checked(skip["inner"][1]["kind"]=="ContinueStmt","only recognized code")
    expect(init(field,"field"),((("construct","QStringView","line"),"sliced"),"part.first",("-","part.stop","part.first")))
    expect(init(split,"at"),"part.separator")
    language=("field.sliced",("opening.size",),("-","at",("opening.size",)))
    code=("field.sliced",("+","at","2"),("-",("-",("-",("field.size",),("closing.size",)),"at"),"2"))
    expect(append,("result.append",("fields",("+","start","part.first"),("field.toString",),
                                  ((language,"toString"),),((code,"toString"),))))
    quick,index,_,first,forward,last,result=paragraphs
    expect(quick["inner"][0],("!",("field.contains","cellBreak","default")))
    expect(init(index,"code"),"field")
    expect(init(first,"start"),"0")
    slash,skip,tick=forward["inner"][-1]["inner"][0]["inner"]
    ch=("operator[]","field","i")
    expect(slash,("&&",("operator==",ch,"92"),("<",("+","i","1"),("field.size",))))
    expect(unique(skip["inner"]),("+=","i","2"))
    expect(tick["inner"][0],("&&",("operator==",ch,"96"),(">",("code.end","i"),"i")))
    expect(unique(tick["inner"][1]["inner"]),("=","i",("code.end","i")))
    boundary,emit,next_=tick["inner"][2]["inner"]
    expect(boundary,("&&",("operator==",ch,"38"),((("field.sliced","i"),"startsWith"),"cellBreak","default")))
    put,advance,copy=emit["inner"]
    for node,end in ((put,"i"),(last,("construct","int",("field.size",)))):
        push,value=strip(node)["inner"]
        expect(push,"result.append")
        checked(list(map(expr,strip(value)["inner"]))==["start",end],"paragraph endpoints")
    expect(advance,("+=","i",("cellBreak.size",)))
    expect(copy,("=","start","i"))
    expect(next_,("++","i"))
    returned(result,"result")


def code_program():
    hd="document/inlinescope.h"
    m=methods(hd,"Markdown::CodeCell",{"owns":1,"separator":1,"collect":1})
    paragraphs=editor_declaration("../document/sourceformat.h","SourceFormat::cellParagraphs",
                                  "FunctionDecl","cellParagraphs")
    check_cells(m,unique(n for n in paragraphs["inner"] if n.get("kind")=="CompoundStmt")["inner"])
    code=(ROOT/"src"/hd).read_text()
    def units(s):
        return "::".join(map(str,map(ord,s)))+"::[]"
    decls=[]
    edges=[]
    for k in ("opening","closing"):
        value=json.loads(unique(re.findall(r'static constexpr QStringView '+k+r'=u(".*");',code)))
        edges.append(value)
        decls.append("Definition code"+k.title()+" : Text := "+units(value)+".")
    writer=editor_declaration("../document/markdown.h","Markdown::codeCellRange","FunctionDecl","codeCellRange")
    lines,scan,lang,css,style,body,emit=unique(n for n in writer["inner"]
                                               if n.get("kind")=="CompoundStmt")["inner"]
    expect(init(lang,"lang"),("languageToken",((("b.blockFormat",),"stringProperty"),"BlockCodeLanguage")))
    expect(init(css,"css"),("fenceCss","b"))
    expect(style["inner"][0],("!",("css.isEmpty",)))
    marker=json.loads(unique(re.findall(r'static constexpr QStringView style=u(".*");',code)))
    checked(marker=='" style="' and [json.loads(s) for s in literals(style)]==[marker],
            "code cell style wrapper")
    decls.append("Definition cellStyleMarker : Text := "+units(marker)+".")
    expect(scan["inner"][-1]["inner"][0]["inner"][0],("!",("sameCodeBlock","b","line")))
    expect(init(body,"body"),("codeCellPayload",("lines.join","10")))
    attr=unique(x for x in walk(style["inner"][1]) if x["kind"]=="CallExpr")
    expect(attr,("attribute","css",True,False))
    payload=editor_declaration("../document/markdown.h","Markdown::codeCellPayload","FunctionDecl","codeCellPayload")
    content,replacements,ret=payload["inner"][-1]["inner"]
    expect(init(content,"body"),("text.toHtmlEscaped",))
    returned(ret,"body")
    checked([json.loads(s) for s in literals(emit)]==[edges[0],'">',edges[1]] and
            [n["referencedDecl"]["name"] for n in walk(emit) if n.get("kind")=="DeclRefExpr"]==
            ["operator+"]*4+["lang","body"],"writer and reader code wrappers")
    # The Qt HTML escape function maps these four units before the
    # table-specific replacements. The latter must never rescan a token.
    names={"<":"&lt;",">":"&gt;",'"':"&quot;","&":"&amp;"}
    parts=[json.loads(s) for s in literals(replacements)]
    checked(len(parts)==2*sum(n.get("name")=="replace" for n in walk(replacements)),
            "literal code substitutions")
    for c,value in zip(parts[::2],parts[1::2]):
        checked(len(c)==1 and value and c not in names and all(c not in old for old in names.values()),
                "code substitutions act per unit")
        names[c]=value
    decls.append("Definition encodeCodeUnit (c:nat) : Text := match c with")
    for c,value in names.items():
        decls.append(f"  | {ord(c)}=>{units(value)}")
    decls.append("  | _=>[c] end.")
    return "\n".join(decls)+"""
Definition languageByte c :=
  negb (orb (orb (orb (orb (orb (Nat.eqb c 34) (Nat.eqb c 60))
    (Nat.eqb c 62)) (Nat.eqb c 124)) (Nat.eqb c 13)) (Nat.eqb c 10)).
Definition bodyByte c := negb (orb (Nat.eqb c 60) (Nat.eqb c 10)).
Fixpoint admitted (f:nat->bool) (s:Text) :=
  match s with []=>true | c::tail=>andb (f c) (admitted f tail) end.
Fixpoint stripStart (prefix field:Text) : option Text :=
  match prefix with
  | []=>Some field
  | c::more=>match field with
    | []=>None
    | d::rest=>if Nat.eqb c d then stripStart more rest else None
    end
  end.
Fixpoint scanAttribute (s:Text) : option (Text*Text) :=
  match s with
  | []=>None
  | c::tail=>if Nat.eqb c 34 then
      match tail with
      | 62::value=>if admitted bodyByte value then Some ([],value) else None
      | _=>None end
    else if languageByte c then
      match scanAttribute tail with Some (l,b)=>Some (c::l,b) | _=>None end
    else None
  end.
Fixpoint scanName (s:Text) : option (Text*Text) :=
  match s with
  | []=>None
  | c::tail=>if Nat.eqb c 34 then
      match tail with
      | 62::value=>if admitted bodyByte value then Some ([],value) else None
      | _=>match stripStart cellStyleMarker s with
           | None=>None
           | Some attr=>match scanAttribute attr with
             | None=>None | Some (css,b)=>Some (cellStyleMarker++css,b) end end end
    else if languageByte c then
      match scanName tail with Some (l,b)=>Some (c::l,b) | _=>None end
    else None
  end.
Definition codeCell (s:Text) :=
  match stripStart codeOpening s with
  | Some payload=>
    let n:=length payload - length codeClosing in
    match stripStart codeClosing (skipn n payload) with
    | Some []=>scanName (firstn n payload)
    | _=>None end
  | _=>None end.
Definition cellOpaque s := match codeCell s with Some _=>true|None=>false end.
Definition paragraphMarker : Text := 38::35::120::50::48::50::57::59::[].
"""


def lower_target(m):
    first,prior,head,gate,index,loop,locate,miss,_,target,edge,append,kind,close,stop,result=m["targetEnd"]
    checked(early(first,"start")==("!","start"),"first row has no incoming edge")
    expect(init(prior,"prior"),("this.rows.at",("-","start","1")))
    expect(init(head,"head"),("lines.at",("-","start","1")))
    test,skip=gate["inner"]
    checked(test["opcode"]=="!" and literals(test)==['u"]("','u"]["'],"link and reference prefixes")
    fn,hard,link,ref=strip(unique(test["inner"]))["inner"]
    expect(fn,"targetContinuation")
    expect(hard,"prior.lineBreak")
    returned(skip,"start")
    for node in (link,ref):
        expect(strip(node)["inner"][0],"head.contains")
    expect(init(index,"first"),"0")
    begin,_,limit,inc,body=loop["inner"]
    expect(init(begin,"p"),"prior.first")
    expect(limit,("<","p","prior.past"))
    expect(inc,("++","p"))
    b,count=body["inner"]
    expect(init(b,"b")["inner"][0],("operator[]","this.bytes","p"))
    expect(count["inner"][0],("!=",("&","b","192"),"128"))
    expect(count["inner"][1],("+=","first",("if",(">=","b","240"),"2","1")))
    nxt=("+","first","1")
    unit=("operator[]","head",nxt)
    expect(locate["inner"][0],("&&",("<",nxt,("head.size",)),("||",
           ("operator!=",("operator[]","head","first"),"93"),("&&",("operator!=",unit,"40"),("operator!=",unit,"91")))))
    expect(locate["inner"][1],("++","first"))
    checked(early(miss,"start")==(">=",nxt,("head.size",)),"hidden suffix only")
    expect(init(target,"target"),("head.mid",nxt,"default"))
    expect(init(edge,"edge"),("target.size",))
    begin,_,limit,inc,put=append["inner"]
    expect(init(begin,"n"),"start")
    expect(limit,("<","n","stop"))
    expect(inc,("++","n"))
    expect(put,("operator+=","target",("operator+","10",("lines.at","n"))))
    expect(init(kind,"kind"),("if",("operator==",("target.front",),"40"),"Target","Label"))
    expect(init(close,"close"),("close","target","0","kind"))
    checked(early(stop,"start")==("<","close","edge"),"only a cross-line closer")
    returned(result,("+","start",((((("construct","QStringView","target"),"first"),"close"),"count"),"10","default")))
    return target_program


def extract_target():
    m=methods("document/inlinescope.h","Markdown::InlineRows",{"targetEnd":3})
    return lower_target(m)


target_program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender InlineProgram SourceLex LocationLoop MathProgram ParserBytes.
Require InlineScope.
Fixpoint suffix (s:Text) :=
 match s with
 | []=>[]
 | c::t=>if andb (Nat.eqb c 93) (orb (Nat.eqb (peek t) 40) (Nat.eqb (peek t) 91))
         then t else suffix t
 end.
Definition following ls := flat_map (fun l:Text=>LF::l) ls.
Definition targetKind (s:Text) := if Nat.eqb (peek s) 40 then Target else Label.
Definition crossed head ls :=
 let group:=head++following ls in
 match close (targetKind head) 0 group with
 | None=>0
 | Some n=>if Nat.ltb n (length head) then 0 else breaks (firstn n group)
 end.
Definition incoming start lineBreak head before ls :=
 let enabled:=targetContinuation lineBreak (InlineScope.hasPair 40 head) (InlineScope.hasPair 91 head) in
 if andb (negb (Nat.eqb start 0)) enabled then
 match suffix (skipn (advance before) head) with
 | []=>start
 | s=>start+crossed s ls
 end else start.
Definition preserve preparing n past :=
 andb (Nat.ltb n past) (orb preparing (Nat.ltb (n+1) past)).
Definition keep preparing n past ink blank definition opaqueBreak :=
 orb opaqueBreak (hiddenDefinition ink blank (orb (andb preparing definition) (preserve preparing n past))).
"""
