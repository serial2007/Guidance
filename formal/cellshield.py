"""Shared table paragraph cuts and code-cell shielding. Data fields and
physical Markdown separators are interleaved in UTF-16 coordinates;
byte ranks are recomputed only after masking complete code fields."""
if __package__:
    from .frames import methods,init,expect,returned,unique,checked,expr
    from .viewport import editor_declaration
    from .mathscope import invocation,scopes,scanner
    from .scopes import check_tags
    from .inlinescope import check_shield
else:
    from frames import methods,init,expect,returned,unique,checked,expr
    from viewport import editor_declaration
    from mathscope import invocation,scopes,scanner
    from scopes import check_tags
    from inlinescope import check_shield


def extract_cell_shield():
    src="document/inlinescope.h"
    m=methods(src,"Markdown::CodeCell",dict(collect=1,fields=2))
    m.update(methods(src,"Markdown::CodeCell::Field",dict(literal=0)))
    m.update(methods("document/formulasource.h","Formula::MathScope",dict(MathScope=1,at=2,close=4,search=4)))
    m.update(methods("document/markdownreader.cpp","Markdown::SourceLines",dict(damaged=4)))
    m["mask"]=editor_declaration("../document/formulasource.h","Formula::maskMarkdown","FunctionDecl",
                                  "maskMarkdown",definition=True)["inner"][-1]["inner"]
    scanner(m)
    scopes(m)
    check_shield(methods(src,"Markdown::InlineRows",dict(shield=1,mathSyntax=1)))
    return lower(m)


def lower(m):
    init_,columns,finish=m["fields"]
    expect(init(init_,"result"),("defaultValue","QList<Field>"))
    expect(columns["inner"][1]["inner"][0]["inner"][-1],("tableCells","line","columns"))
    trim,cell,paras=columns["inner"][-1]["inner"]
    expect(trim,("trimCellPadding","line","a","z"))
    expect(init(cell,"cell"),((("construct","QStringView","line"),"sliced"),"a",("-","z","a")))
    expect(paras["inner"][1]["inner"][0]["inner"][-1],("cellParagraphs","cell"))
    expect(paras["inner"][-1],("result.append",("fields",("+","a","p"),("+","a","q"),
        ("separator",("cell.sliced","p",("-","q","p"))))))
    returned(finish,"result")
    returned(unique(m["literal"]),(">=","this.separator","0"))
    check_tags(m["damaged"])
    invocation(m["mask"])
    body=m["mask"][-3]["inner"][1]["inner"]
    expect(init(body[16],"index"),("construct","int",("items.size",)))
    expect(body[20],("operator+=","out",("formulaPlaceholder","index","tokenPrefix")))
    display,adjust,plain=body[19]["inner"]
    expect(display,"display")
    expect(plain,("=","i","after"))
    edges,left,right,decision=adjust["inner"]
    checked([expr(d["inner"][-1]) for d in edges["inner"]]==["i","after"],"padding starts outside the receipt")
    for loop,p,guard,step in [(left,("-","start","1"),"start",("--","start")),
            (right,"stop",("<","stop",("source.size",)),("++","stop"))]:
        unit=("source.at",p)
        expect(loop["inner"][0],("&&",guard,("horizontalPadding",unit)))
        expect(loop["inner"][1],step)
    edge,trim,keep=decision["inner"]
    expect(edge,("&&",("||",("!","start"),("operator==",("source.at",("-","start","1")),"10")),
              ("||",("==","stop",("source.size",)),("operator==",("source.at","stop"),"10"))))
    chop,carry=trim["inner"]
    expect(chop["inner"][0],("&&",("!",("out.isEmpty",)),("horizontalPadding",("out.back",))))
    expect(chop["inner"][1],("out.chop","1"))
    expect(carry,("=","i","stop"))
    expect(keep,("=","i","after"))
    return program


program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender InlineProgram SourceLex SourceMarkup MathProgram MathKernel FormulaReceiptsProgram.
(* first and stop produced by a+p and a+q. A value is one trimmed
   paragraph; intervening padding, pipes and cell breaks remain gaps. *)
Record Field:=field { gap:Text; body:Text }.
Definition original x:=gap x++body x.
Definition painted x:=
 if cellOpaque (body x) then map (fun _=>120) (body x) else body x.
Definition prepared x:=gap x++painted x.
Definition row (xs:list Field) tail:=flat_map original xs++tail.
Definition syntaxRow (xs:list Field) tail:=flat_map prepared xs++tail.
Definition limits offset x:=let a:=offset+length (gap x) in
 span a (a+length (body x)) (cellOpaque (body x)).
Fixpoint boundaries xs offset:=match xs with []=>[]
 | h::t=>let b:=limits offset h in let rest:=boundaries t (stop b) in
   if Nat.ltb (first b) (stop b) then b::rest else rest end.
Definition atPosition rs raw syntax p:=
 let bound:=owner p (length raw) rs in
 if opaque bound then None else
 let remaining:=stop bound-p in
 issue (selected raw p remaining) (selected syntax p remaining).
Definition skipUnit s:=
 let a:=peek s in let b:=peek (skipn 1 s) in
 if openMath a b then mathWidth (Nat.eqb a 36) (displayMath a b)
 else plainStep a b (negb (isEmpty (skipn 1 s))).
Definition pad := ContainerProgram.horizontal.
Definition atBreak s:=match s with []=>true|c::_=>Nat.eqb c 10 end.
Definition alone before after :=
 andb (atBreak (dropWhile pad (reverseText before))) (atBreak (dropWhile pad after)).
Definition resume (display:bool) before after:=
 if andb display (alone before after) then dropWhile pad after else after.
"""

# MathScope::search is shared by plain spans, cells and the whole-row
# candidate scanner. Order requests by actual from position. The answer
# is an absolute count, but First and closeAt use suffix coordinates.
program+="""
Definition bucket (d m:bool):=2*(if d then 1 else 0)+(if m then 1 else 0).
Definition Cache:=nat->nat.
Definition save (state:Cache) d m bound :Cache :=
 fun index=>if Nat.eqb index (bucket d m) then bound else state index.
Definition search (state:Cache) d m pos s:option nat*Cache :=
 if Nat.ltb pos (state (bucket d m)) then (None,state) else
 match closeAt d m s with
 | None=>(None,save state d m (pos+failedEnd m s))
 | Some k=>(Some (pos+k),state) end.
"""

program+="""
Definition probe state base raw syntax:option Receipt*Cache :=
 let c:=peek syntax in let y:=peek (skipn 1 syntax) in
 match leading c y (openMath c y) with
 | MathStart=>
   let d:=Nat.eqb c 36 in let m:=displayMath c y in
   let w:=mathWidth d m in let from:=base+w in
   let '(found,updated):=search state d m from (skipn w syntax) in
   match found with
   | None=>(None,updated)
   | Some pos=>let n:=pos-from in let v:=firstn n (skipn w raw) in
     if blank v then (None,updated)
     else (Some (item m (decodePayload (trim v)) (w+n+w)),updated)
   end
 | _=>(None,state) end.
Definition used syntax (r:option Receipt) :=
 match r with Some v=>width v | None=>skipUnit syntax end.
Definition recordHit base (r:option Receipt) (tail:list (nat*Receipt)) :=
 match r with Some v=>(base,v)::tail|None=>tail end.
(* Project away the masked-output buffer. The function below emits
   coordinates relative to the unmodified physical input. *)
Fixpoint runField fuel state base (raw syntax:Text):list (nat*Receipt)*Cache:=
 match fuel,syntax with
 | 0,_|_,[]=>([],state)
 | S k,_::t=>
   let '(r,updated):=probe state base raw syntax in
   let n:=used syntax r in
   let '(hits,final):=runField k updated (base+n) (skipn n raw) (skipn n syntax) in
   (recordHit base r hits,final) end.
"""
