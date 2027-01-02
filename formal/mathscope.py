"""Extract the physical math scanner, field transitions and receipt bounds.

Each successful scan consumes one or two UTF-16 units per iteration.
The list in MathProgram is exactly the suffix [from, span.stop), not
the unbounded remainder of the document. External grid and container
classifications are observations. Check that the shipped pipeline passes
their actual coordinates and cannot widen the issued view.
"""
if __package__:
    from .pieces import definition
    from .frames import methods, init, returned, early, expect
    from .viewport import checked, expr, editor_declaration, unique, strip, walk
else:
    from pieces import definition
    from frames import methods, init, returned, early, expect
    from viewport import checked, expr, editor_declaration, unique, strip, walk


def peeks(unit, following):
    expect(init(unit, "unit"), ((("text.at","i"),"unicode"),))
    i = ("+","i","1")
    expect(init(following,"next"), ("if",("<",i,("text.size",)),((("text.at",i),"unicode"),),"0"))


def scanner(m):
    scan, miss = m["close"]
    checked(scan["kind"]=="ForStmt", "math close loop")
    start, _, limit, step, block = scan["inner"]
    expect(init(start,"i"),"from")
    expect(limit,("<","i",("text.size",)))
    expect(step,("++","i"))
    unit, following, found, stop, skip = block["inner"]
    peeks(unit,following)
    checked(early(found,"i")==("closesMath","dollar","display","unit","next"),"first unescaped closing")
    none = ("-","1")
    checked(early(stop,none)==("stopsInline","display","unit"),"line boundary")
    expect(skip["inner"][0],("&&",("quotesNext","unit","next"),("<",("+","i","1"),("text.size",))))
    expect(skip["inner"][1],("++","i"))
    returned(miss,none)

    cache, cached, call, absent, result = m["search"]
    expect(init(cache,"past"),("operator[]","this.failedUntil",
           ("+",("*","2",("construct","int","dollar")),("construct","int","display"))))
    checked(early(cached,none)==("<","from","past"),"cached negative suffix")
    expect(init(call,"found"),("close","text","from","dollar","display"))
    expect(absent["inner"][0],("<","found","0"))
    begin, until = absent["inner"][1]["inner"]
    expect(begin,("=","past","from"))
    expect(until["inner"][0],("&&",("<","past",("text.size",)),
           ("!",("stopsInline","display",((("text.at","past"),"unicode"),)))))
    expect(until["inner"][1],("++","past"))
    returned(result,"found")


def scopes(m):
    single, grid, _, _, tables, _, _, rows = m["MathScope"]
    checked(early(single,None)==("!",("text.contains","10","default")),"single physical row")
    expect(init(grid,"grids"),("text.contains","124","default"))
    expect(init(tables,"tables"),("if","grids",("tableRows","text"),("rect",)))
    expect(rows["inner"][1]["inner"][0]["inner"][-1],((("construct","QStringView","text"),"tokenize"),"10"))
    first,end,past,advance,grid,step,kind,open_,close,cross,opaque,fields = rows["inner"][-1]["inner"]
    expect(init(first,"first"),("construct","int",("-",("line.data",),("text.constData",))))
    expect(init(end,"end"),("+","first",("construct","int",("line.size",))))
    expect(init(past,"past"),("+","end",("construct","int",("<","end",("text.size",)))))
    tab = ("operator[]","tables","table")
    live = ("<","table",("tables.size",))
    expect(advance["inner"][0],("&&",live,(">","row",("+",(tab,"first"),(tab,"rows")))))
    expect(advance["inner"][1],("++","table"))
    expect(init(grid,"grid"),("&&",live,(">=","row",(tab,"first"))))
    expect(step,("++","row"))
    expect(init(kind,"kind"),("if","fences",(("context.scan","line"),"kind"),"Prose"))
    expect(open_["inner"][0],("==","kind","Open"))
    expect(open_["inner"][1],("=","opening","first"))
    expect(close["inner"][0],("&&",("==","kind","Close"),(">=","opening","0")))
    expect(close["inner"][1],("this.spans.append",("fields",("exchange","opening",("-","1")),"past",True)))
    fence = ("!=","kind","Prose")
    expect(cross["inner"][0],("crossMath",True,((("line.trimmed",),"isEmpty"),),fence,"grid"))
    expect(opaque["inner"][0],fence)
    checked(all(node["inner"][1]["kind"]=="ContinueStmt" for node in (cross,opaque)), "row continuation")
    cond,columns,blank=fields["inner"]
    expect(cond,"grid")
    parts,=columns["inner"]
    expect(parts["inner"][1]["inner"][0]["inner"][-1],("fields",("line.toString",),(tab,"columns")))
    left,append=parts["inner"][-1]["inner"]
    expect(left,("<","part.first","part.stop"))
    expect(append,("this.spans.append",("fields",("+","first","part.first"),("+","first","part.stop"),("part.literal",))))
    expect(blank["inner"][0],("<","first","past"))
    expect(blank["inner"][1],("this.spans.append",("fields","first","past",True)))

    scan, tail, span, before, end = m["at"]
    count, item = ("this.spans.size",), ("this.spans.at","this.cursor")
    expect(scan["inner"][0],("&&",("<","this.cursor",count),("<=",(item,"stop"),"pos")))
    expect(scan["inner"][1],("++","this.cursor"))
    checked(early(tail,("fields","pos","end",False))==("==","this.cursor",count),"no next boundary")
    expect(init(span,"here"),item)
    checked(early(before,("fields","pos","here.first",False))==("<","pos","here.first"),"do not cross next owner")
    returned(end,"here")


def invocation(b):
    expect(init(b[-4],"syntax"),("mathSyntax",("if",("&&","shield",("==",("shield.size",),
        ("source.size",))),("*","shield"),("shield","source"))))
    check, body = b[-3]["inner"]
    expect(check,("<","i",("source.size",)))
    (span, copy, original, bound, unit, following, lead, plain, dollar, display, width, start,
     close, _, content, empty, _, stop, issue, _, _) = body["inner"]
    expect(init(span,"span"),("scopes.at","i",("construct","int",("source.size",))))
    expect(copy["inner"][0],"span.opaque")
    value, next_, halt = copy["inner"][1]["inner"]
    expect(value,("operator+=","out",((("construct","QStringView","source"),"sliced"),"i",("-","span.stop","i"))))
    expect(next_,("=","i","span.stop"))
    checked(halt["kind"]=="ContinueStmt","opaque span")
    expect(init(original,"raw"),((("construct","QStringView","source"),"first"),"span.stop"))
    expect(init(bound,"text"),((("construct","QStringView","syntax"),"first"),"span.stop"))
    peeks(unit,following)
    expect(init(lead,"lead"),("leading","unit","next",("openMath","unit","next")))
    expect(plain["inner"][0],("!=","lead","MathStart"))
    advance,copy,move,skip=plain["inner"][1]["inner"]
    expect(init(advance,"width"),("if",("&&",("quotesNext","unit","next"),
           ("<",("+","i","1"),("text.size",))),"2","1"))
    expect(copy,("operator+=","out",("raw.sliced","i","width")))
    expect(move,("+=","i","width"))
    checked(skip["kind"]=="ContinueStmt","only visible escapes may skip another unit")
    expect(init(dollar,"dollar"),("==","unit","36"))
    expect(init(display,"display"),("displayMath","unit","next"))
    expect(init(width,"width"),("construct","int",("mathWidth","dollar","display")))
    expect(init(start,"from"),("+","i","width"))
    expect(init(close,"close"),("scopes.search","text","from","dollar","display"))
    expect(init(content,"payload"),("if",(">","close","from"),
           ((("raw.sliced","from",("-","close","from")),"trimmed"),),("rect",)))
    expect(empty["inner"][0],("payload.isEmpty",))
    value,next_,halt=empty["inner"][1]["inner"]
    expect(value,("operator+=","out",("raw.sliced","i","width")))
    expect(next_,("=","i","from"))
    checked(halt["kind"]=="ContinueStmt","empty or unclosed math cannot emit an object")
    expect(init(stop,"after"),("+","close","width"))
    expect(issue,("items.append",("fields",("read","payload"),"display","i","after")))


def field_selection(choose, fields):
    absent, obtain, count, grouped, balanced, ambiguous, fallback = choose
    span = ("fieldsOf","line",True)
    checked(early(absent,span)==("!","expected"),"without header arity")
    expect(init(obtain,"fields"),("fieldsOf","line",False))
    checked(early(count,"fields")==("<=",("fields.size",),"expected"),"raw columns have precedence")
    expect(init(grouped,"whole"),("wholeFields","line","fields","expected"))
    checked(early(balanced,"whole")==("==",("whole.size",),"expected"),"complete fields precede inline spans")
    checked(early(ambiguous,"fields")==("&&",("<",("whole.size",),"expected"),
            ("!",("openTail","line","fields"))),"conflicting complete fields stay literal")
    returned(fallback,span)

    def append(call, end):
        from_, pair = strip(call)["inner"]
        expect(from_,"fields.append")
        first,last=strip(pair)["inner"]
        expect(first,("+","offset","start"))
        expect(last,("+","offset",end))

    payload, text, skip_, offset, _, _, code_index, start, scan, trailing, done = fields
    expect(init(payload,"payload"),("tablePayload","line"))
    checked(early(skip_,("defaultValue","QList<QPair<int, int>>"))==
            ("||",("!",("text.contains","124","default")),(("read","payload"),"marker")),
            "container payload, not the full row, determines a table field")
    expect(init(code_index,"code"),("if","spans","text",("rect",)))
    expect(init(text,"text"),("payload.trimmed",))
    expect(init(offset,"offset"),("construct","int",("-",("text.data",),("line.constData",))))
    expect(init(start,"start"),("if",("text.startsWith","124"),"1","0"))
    begin, _, upper, advance, body = scan["inner"]
    expect(init(begin,"i"),"start")
    expect(upper,("<","i",("text.size",)))
    expect(advance,("++","i"))
    unit, following, lead, branch = body["inner"]
    peeks(unit,following)
    expect(init(lead,"lead"),("leading","unit","next",("&&","spans",("openMath","unit","next"))))
    test, formula, rest = branch["inner"]
    expect(test,("==","lead","MathStart"))
    dollar,display,width,find,accept = formula["inner"]
    expect(init(dollar,"dollar"),("==","unit","36"))
    expect(init(display,"display"),("displayMath","unit","next"))
    expect(init(width,"width"),("construct","int",("mathWidth","dollar","display")))
    expect(init(find,"close"),("math.search","text",("+","i","width"),"dollar","display"))
    expect(accept["inner"][1],("=","i",("-",("+","close","width"),"1")))
    expect(accept["inner"][2],("+=","i",("-","width","1")))
    slash,skip,mixed = rest["inner"]
    expect(slash,("==","lead","EscapeStart"))
    expect(unique(skip["inner"]),("++","i"))
    code, active, sep = mixed["inner"]
    expect(code,("&&","spans",("==","lead","CodeStart")))
    read,skip=active["inner"]
    expect(init(read,"end"),("code.end","i"))
    expect(skip["inner"][0],(">","end","i"))
    expect(skip["inner"][1],("=","i",("-","end","1")))
    expect(sep["inner"][0],("==","lead","FieldEdge"))
    emit,save=sep["inner"][1]["inner"]
    append(emit,"i")
    expect(save,("=","start",("+","i","1")))
    expect(trailing["inner"][0],("||",("<","start",("text.size",)),("fields.isEmpty",)))
    append(trailing["inner"][1],("construct","int",("text.size",)))
    returned(done,"fields")



def complete_group(body):
    _,_,_,_,text,loop,done=body
    expect(init(text,"text"),("construct","QStringView","line"))
    begin,_,limit,step,block=loop["inner"]
    expect(init(begin,"field"),"0")
    expect(limit,("<","field",("raw.size",)))
    expect(step,("++","field"))
    first,_,trim,unit,nxt,branch,emit=block["inner"]
    expect(init(first,"first"),(("raw.at","field"),"first"))
    expect(trim,("trimCellPadding","text","start","end"))
    for declaration,name,at in ((unit,"unit","start"),(nxt,"next",("+","start","1"))):
        expect(init(declaration,name),("if",("<",at,"end"),((("text.at",at),"unicode"),),"0"))
    expect(branch["inner"][0],("openMath","unit","next"))
    dollar,display,width,start,slot,refresh,merge=branch["inner"][1]["inner"]
    expect(init(dollar,"dollar"),("==","unit","36"))
    expect(init(display,"display"),("displayMath","unit","next"))
    expect(init(width,"width"),("construct","int",("mathWidth","dollar","display")))
    expect(init(start,"from"),("+","start","width"))
    expect(init(slot,"hit"),("operator[]","ends",
           ("+",("*","2",("construct","int","dollar")),("construct","int","display"))))
    expect(refresh["inner"][0],(">","from","hit.close"))
    search,clear,success=refresh["inner"][1]["inner"]
    expect(search,("=","hit.close",("math.search","text","from","dollar","display")))
    expect(clear,("=","hit.atEdge",False))
    expect(success["inner"][0],(">=","hit.close","0"))
    past,scan,_,pad,completes=success["inner"][1]["inner"]
    expect(init(past,"past"),("+","hit.close","width"))
    expect(scan["inner"][0],("&&",("<",("+","hit.field","1"),("raw.size",)),
           ("<",(("raw.at","hit.field"),"second"),"past")))
    expect(scan["inner"][1],("++","hit.field"))
    expect(pad,("trimCellPadding","text","left","last"))
    expect(completes,("=","hit.atEdge",("==","left","last")))
    expect(merge["inner"][0],("&&",("&&","hit.atEdge",(">","hit.field","field")),
           ("<=",("-","hit.field","field"),("-",("raw.size",),"expected"))))
    expect(merge["inner"][1],("=","field","hit.field"))
    method,pair=strip(emit)["inner"]
    expect(method,"result.append")
    checked([expr(x) for x in strip(pair)["inner"]]==["first",(("raw.at","field"),"second")],
            "preserve complete field ends")
    returned(done,"result")


def repair_path(m):
    # Verify both branches of the grammar handoff. Masked intervals
    # preserve LF. A surviving slash needs a real literal pair, not
    # an arbitrary ampersand or a closer inside a child expression.
    ctor=m["damaged"]
    loop=unique(x for x in ctor if x["kind"]=="CXXForRangeStmt" and
                any(v.get("referencedDecl",{}).get("name")=="math" for v in walk(x)))
    init_,_,bound,inc,body=loop["inner"][-1]["inner"][-1]["inner"]
    expect(init(init_,"j"),"item.start")
    expect(bound,("<","j","item.end"))
    expect(inc,("++","j"))
    p=("subscript","p","j")
    expect(body["inner"][0],("operator!=",p,"10"))
    expect(body["inner"][1],("operator=",p,("operator=",("subscript","q","j"),"120")))
    condition,out=m["literal"][0]["inner"]
    expect(condition["inner"][0]["inner"][0],("||",("part.contains","36"),("part.contains","96")))
    expect(out["inner"][0],("=","this.fault",True))
    bypass=m["text"][18]
    checked(early(bypass,None)==("||",("this.quotedEvent","type","point","count","end","target"),
            ("!=","type","MD_TEXT_NORMAL")),"only literal callbacks can open syntax")


def extract_math_scope():
    src="document/formulasource.h"
    m=methods(src,"Formula::MathScope",{"MathScope":1,"at":2,"close":4,"search":4})
    scanner(m)
    scopes(m)
    mask=editor_declaration("../"+src,"Formula::maskMarkdown","FunctionDecl","maskMarkdown")
    invocation(unique(n for n in mask["inner"] if n["kind"]=="CompoundStmt")["inner"])
    trim, plain, _, parsed, view=definition("tablePayload")
    expect(trim,("operator=","line",("line.trimmed",)))
    checked(early(plain,"line")==("line.startsWith","124"),"an outer pipe has no enclosing marker")
    expect(init(parsed,"parsed"),("context.scan","line"))
    returned(view,("line.sliced","parsed.prefix"))
    field_selection(definition("(anonymous namespace)::selectedFields"),definition("(anonymous namespace)::fieldsOf"))
    complete_group(definition("(anonymous namespace)::wholeFields"))
    rows=methods("document/markdownreader.cpp","Markdown::SourceLines",{"damaged":4})
    inline="document/inlinescope.h"
    rows.update(methods(inline,"Markdown::InlineRows",{"text":3}))
    rows.update(methods(inline,"Markdown::InlineRows::Row",{"literal":1}))
    repair_path(rows)
    return program


program = """From Corelib Require Import Lists.ListDef.
Require Import EditRender MathKernel ScopeProgram.
Definition peek (s:Text) := match s with []=>0 | x::_=>x end.
(* Non-formula branch of maskMarkdown, bounded by the current scope. *)
Definition plainStep (unit next:nat) (more:bool) :=
  if andb (quotesNext unit next) more then 2 else 1.
Definition bump (n:nat) (x:option nat) := match x with None=>None|Some k=>Some (n+k) end.
Fixpoint closeAt (d m:bool) (s:Text) : option nat :=
  match s with
  | []=>None
  | x::xs=>if closesMath d m x (peek xs) then Some 0 else
           if stopsInline m x then None else
           match xs with
           | []=>None
           | y::ys=>if quotesNext x y then bump 2 (closeAt d m ys)
                    else bump 1 (closeAt d m xs)
           end
  end.
Fixpoint failedEnd (m:bool) (s:Text) :=
  match s with
  | []=>0
  | x::xs=>if stopsInline m x then 0 else S (failedEnd m xs)
  end.
Record Span := span { first:nat; stop:nat; opaque:bool }.
Fixpoint owner (i end_:nat) (regions:list Span) :=
  match regions with
  | [] => span i end_ false
  | a::rest => if Nat.leb (stop a) i then owner i end_ rest
               else if Nat.ltb i (first a) then span i (first a) false else a
  end.
Definition searchIn d m (s:Text) i regions :=
  let limit:=owner i (length s) regions in
  if opaque limit then None else
    let data:=firstn (stop limit) s in
    let start:=i+mathWidth d m in
    match closeAt d m (skipn start data) with
    | None=>None
    | Some k=>Some (start+k+mathWidth d m)
    end.
(* Once admitted as a row, the text passed here starts after any
   initial bar. offset includes the original whitespace prefix. *)
Fixpoint rawFields (offset start i:nat) (s:Text) : list Span :=
  match s with
  | [] => if Nat.ltb start i then [span (offset+start) (offset+i) false] else []
  | x::rest =>
    if Nat.eqb x 92 then match rest with
      | []=>[span (offset+start) (offset+S i) false]
      | _::tail=>rawFields offset start (S (S i)) tail
    end else
    if Nat.eqb x 124 then span (offset+start) (offset+i) false::rawFields offset (S i) (S i) rest
    else rawFields offset start (S i) rest
  end.
Definition fieldChoice (columns:nat) (raw rich:list Span) :=
  if Nat.eqb columns 0 then rich else
  if Nat.leb (length raw) columns then raw else rich.
Definition extraChoice (columns:nat) (raw whole rich:list Span) (trailing:bool) :=
  if Nat.eqb (length whole) columns then whole else
  if andb (Nat.ltb (length whole) columns) (negb trailing) then raw else rich.
Definition gridChoice (columns:nat) (raw whole rich:list Span) (trailing:bool) :=
  if Nat.eqb columns 0 then rich else
  fieldChoice columns raw (extraChoice columns raw whole rich trailing).
Definition groupEnd (edge:bool) (field right total columns:nat) :=
  if andb (andb edge (Nat.ltb field right)) (Nat.leb (right-field) (total-columns))
  then right else field.
Definition maskUnit c := if Nat.eqb c 10 then c else 120.
Fixpoint pairedTail (stack:Text) (s:Text) :=
  match s with
  | []=>false
  | c::xs=>
    if orb (Nat.eqb c 40) (Nat.eqb c 91) then pairedTail (c::stack) xs else
    if orb (Nat.eqb c 41) (Nat.eqb c 93) then
      match stack with
      | []=>false
      | x::rest=>if Nat.eqb x (if Nat.eqb c 41 then 40 else 91)
        then match rest with []=>true | _=>pairedTail rest xs end else false
      end
    else pairedTail stack xs
  end.
Definition mathFault (dollar display:bool) (suffix:Text) :=
  if dollar then true else negb (pairedTail [if display then 91 else 40] suffix).

"""


def extract_receipts():
    # Projection of the successful item append. The caller supplies only
    # a bounded slice of the original spelling and the aligned projection.
    # The soundness of working at a suffix instead of absolute coordinates
    # is a property of the resulting program (see FormulaReceipts.v).
    mask=editor_declaration("../document/formulasource.h","Formula::maskMarkdown","FunctionDecl","maskMarkdown")
    invocation(unique(n for n in mask["inner"] if n["kind"]=="CompoundStmt")["inner"])
    return """From Corelib Require Import Lists.ListDef.
Require Import EditRender SourceLex SourceMarkup InlineProgram MathKernel MathProgram.
Record Receipt:=item { displayed:bool; payload:Text; width:nat }.
Definition issue raw syntax :=
 let unit:=peek syntax in let next:=peek (skipn 1 syntax) in
 match leading unit next (openMath unit next) with
 | MathStart=>
   let d:=Nat.eqb unit 36 in let m:=displayMath unit next in let w:=mathWidth d m in
   match closeAt d m (skipn w syntax) with
   | None=>None
   | Some n=>let value:=firstn n (skipn w raw) in
      if blank value then None else Some (item m (decodePayload (trim value)) (w+n+w))
   end
 | _=>None end.
"""
