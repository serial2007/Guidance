"""Lift both column fallbacks. Offsets stay in physical UTF-16 units.
A valid span consumes its complete spelling, failed starts consume
only the opener. wholeFields can coalesce only adjacent intervals.
"""
if __package__:
    from .mathscope import definition,field_selection,complete_group,editor_declaration,expect,walk,init,strip,returned,early,checked
else:
    from mathscope import definition,field_selection,complete_group,editor_declaration,expect,walk,init,strip,returned,early,checked


def extract_grid_scan():
    empty,trim,finish=definition("(anonymous namespace)::openTail")
    checked(early(empty,False)==("fields.isEmpty",),"an absent field has no closing delimiter")
    expect(init(trim,"text"),((("tablePayload","line"),"trimmed"),))
    last=(("fields.last",),"second")
    bound=("-",("+",("-",("text.data",),("line.constData",)),("text.size",)),"1")
    returned(finish,("&&",("&&",("!",("text.startsWith","124")),("text.endsWith","124")),
                     ("==",last,bound)))
    fields,completion,result=definition("tableCells")
    expect(init(fields,"fields"),("selectedFields","line","expected"))
    gate,emit=completion["inner"]
    expect(gate,("&&",("==",("+",("fields.size",),"1"),"expected"),("openTail","line","fields")))
    target,value=strip(emit)["inner"]
    expect(target,"fields.append")
    first,stop=strip(value)["inner"]
    expect(first,("+",last,"1"))
    expect(stop,("construct","int",("line.size",)))
    returned(result,"fields")
    parts=[definition(x) for x in ("(anonymous namespace)::selectedFields","(anonymous namespace)::fieldsOf",
                                   "(anonymous namespace)::wholeFields")]
    padding=editor_declaration("../document/sourceformat.h","SourceFormat::trimCellPadding",
                               "FunctionDecl","trimCellPadding")["inner"][-1]["inner"]
    helper=editor_declaration("../document/sourceformat.h","SourceFormat::horizontalPadding",
                              "FunctionDecl","horizontalPadding")["inner"][-1]
    return lower(parts,[helper,*padding])


def lower(parts,padding):
    choose,raw,whole=parts
    field_selection(choose,raw)
    complete_group(whole)
    branch=raw[-3]["inner"][-1]["inner"][-1]["inner"][1]["inner"][-1]
    start=("+","i","width")
    data=("text.sliced",start,("-",("-","close","i"),"width"))
    expect(branch["inner"][0],("&&",(">","close",start),("!",((((data,"trimmed"),),"isEmpty"),))))
    helper,left,right=padding
    body=next(n for n in walk(helper) if n["kind"]=="ReturnStmt")
    expect(body["inner"][0],("||",("operator==","c","32"),("operator==","c","9")))
    for loop,op,a,b,pos,step in [(left,"<","left","right","left","++"),
                                  (right,">","right","left",("-","right","1"),"--")]:
        expect(loop["inner"][0],("&&",(op,a,b),("horizontalPadding",("line.at",pos))))
        expect(loop["inner"][1],(step,a))
    return program


program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender InlineProgram MathKernel MathProgram ContainerProgram SourceLex
 FormulaReceiptsProgram CellShieldProgram.
Definition trimmedField s :=
 reverseText (dropWhile horizontal (reverseText (dropWhile horizontal s))).
(* endCode is the absolute past of a run supplied by CellCode. A hit
   consumes k additional units after the first. Passing the end of an
   incomplete escape finishes at text.size(), not i. *)
Definition skipMore (endCode:nat->nat) i c t :=
 let s:=c::t in
 match leading c (peek t) (openMath c (peek t)) with
 | MathStart=>Nat.pred (used s (issue s s))
 | EscapeStart=>1
 | CodeStart=>endCode i-S i
 | _=>0 end.
Definition atPipe c t:=match leading c (peek t) (openMath c (peek t)) with
 | FieldEdge=>true|_=>false end.
Fixpoint richFields fuel (endCode:nat->nat) off start i (s:Text) :list Span :=
 match fuel,s with
 | 0,_ | _,[]=>if Nat.ltb start i then [span (off+start) (off+i) false] else []
 | S n,c::t=>
   if atPipe c t then
     span (off+start) (off+i) false::richFields n endCode off (S i) (S i) t
   else let k:=skipMore endCode i c t in
        richFields n endCode off start (length (firstn k t)+S i) (skipn k t)
 end.
(* A candidate may extend an existing interval through the last accepted
   raw field. The following iteration starts on the next raw field. *)
Fixpoint through k (one:Span) rest : Span*list Span :=
 match k,rest with
 | S n,h::t=>through n (span (first one) (stop h) false) t
 | _,_ =>(one,rest) end.
Definition Candidate:=nat->bool*nat.
Fixpoint wholeFields fuel hits total columns i (xs:list Span) : list Span :=
 match fuel,xs with
 | 0,_ | _,[]=>[]
 | S n,h::t=>
   let '(edge,rhs):=(hits:Candidate) i in
   let z:=groupEnd edge i rhs total columns in
   let '(merged,remaining):=through (z-i) h t in
   merged::wholeFields n hits total columns (S z) remaining end.
(* At the outer row only, the final field decision includes the
   accumulated fields.isEmpty() check. An empty recursive suffix after
   an emitted field still contributes no additional column. *)
Definition closeRow off start (xs:list Span):list Span:=
 match xs with []=>[span (off+start) (off+start) false] | _=>xs end.
Definition columns n off start s endCode hits trailing :=
 let raw:=rawFields off start start s in
 let rich:=richFields (length s) endCode off start start s in
 let whole:=wholeFields (length raw) hits (length raw) n 0 raw in
 closeRow off start (gridChoice n raw whole rich trailing).
"""
