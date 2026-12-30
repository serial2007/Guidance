"""The display point supplied by the input receipt indexes the *old* cell.
Its physical field has already been found by BodyOwners::cell. Check every
conversion from the two table frame edges down to the paragraph interval.
"""
if __package__:
    from .frames import methods,init,expect,returned,arrow,early
    from .viewport import checked,unique,expr,lower,editor_declaration,walk
else:
    from frames import methods,init,expect,returned,arrow,early
    from viewport import checked,unique,expr,lower,editor_declaration,walk


def coordinates(b):
    (grant,missing,begin,end,invalid,body,raw,split,shape,offset,before,part,start,lf,done)=b
    none=("defaultValue","std::optional<Line>")
    expect(init(grant,"field"),("this.cell","source","visible","table","slot"))
    checked(early(missing,none)==("!",("field.operator bool",)),"frame binding")
    expect(init(begin,"begin"),("+",("visible.original",("-",("slot.firstPosition",),"1")),"1"))
    expect(init(end,"end"),("visible.original",("slot.lastPosition",)))
    checked(early(invalid,none)==("||",("||",("||",("<=","begin","0"),("<","point","begin")),
            (">","point","end")),(">","end",("visible.text.size",))),"original frame extent")
    def slice_(key,a,b):
        return ((("construct","QStringView",key),"sliced"),a,("-",b,a))
    expect(init(body,"body"),slice_("visible.text","begin","end"))
    at=arrow("field","first")
    expect(init(raw,"raw"),slice_("source",at,arrow("field","last")))
    expect(init(split,"parts"),("cellParagraphs","raw"))
    checked(early(shape,none)==("!=",("+",("body.count","10","default"),"1"),("parts.size",)),
            "no ordinal pairing of unequal paragraph sequences")
    expect(init(offset,"offset"),("-","point","begin"))
    expect(init(before,"preceding"),("body.first","offset"))
    expect(init(part,"part"),("parts.at",("preceding.count","10","default")))
    expect(init(start,"first"),("+",("construct","int",("preceding.lastIndexOf","10","default")),"1"))
    expect(init(lf,"lf"),("construct","int",("body.indexOf","10","offset","default")))
    returned(done,("construct","Line",("fields",
         ("fields",("+","begin","first"),("if",("<","lf","0"),"end",("+","begin","lf"))),
         ("fields",("+",at,"part.first"),("+",at,"part.second")),*("fieldDefault",)*4)))


def pairing(m):
    decide=unique(m["owns"])
    checked(decide["kind"]=="ReturnStmt","delimiter ownership")
    term=lower(expr(unique(decide["inner"])),{"same":"same","pairedHere":"pairedHere"})
    fast,_,number,loop=m["CellCode"]
    checked(early(fast,None)==("!",("field.contains","96","default")),"code marker")
    expect(init(number,"paragraph"),"0")
    begin,_,bound,_,body=loop["inner"]
    expect(init(begin,"i"),("construct","int",("field.size",)))
    expect(bound,(">","i","0"))
    regular,past,back,width,lookup,same,remember,record=body["inner"]
    before=("operator[]","field",("-","i","1"))
    expect(regular["inner"][0],("operator!=",before,"96"))
    retreat,separator,advance=regular["inner"][1]["inner"]
    expect(retreat,("--","i"))
    checked(advance["kind"]=="ContinueStmt","ordinary unit")
    expect(separator["inner"][0],("&&",("operator==",("operator[]","field","i"),"38"),
             ((("field.sliced","i"),"startsWith"),"cellBreak","default")))
    first,slashes,count=separator["inner"][1]["inner"]
    expect(init(first,"first"),"i")
    expect(slashes["inner"][0],("&&",(">","first","0"),("operator==",
            ("operator[]","field",("-","first","1")),"92")))
    expect(slashes["inner"][1],("--","first"))
    expect(count["inner"][0],("==",("%",("-","i","first"),"2"),"0"))
    expect(count["inner"][1],("++","paragraph"))
    expect(init(past,"past"),"i")
    expect(back["inner"][0],("&&",(">","i","0"),("operator==",before,"96")))
    expect(back["inner"][1],("--","i"))
    expect(init(width,"width"),("-","past","i"))
    expect(init(lookup,"later"),("next.constFind","width"))
    valid=("operator!=","later",("next.cend",))
    expect(init(same,"same"),("&&",valid,("==",arrow("later","paragraph"),"paragraph")))
    expect(remember["inner"][0],("&&",valid,("owns","same",arrow("later","pairedHere"))))
    expect(remember["inner"][1],("this.ends.insert","i",arrow("later","past")))
    expect(record,("next.insert","width",("fields","past","paragraph","same")))
    returned(unique(m["end"]),("this.ends.value","start","start"))
    return term


def extract_paragraphs():
    named=editor_declaration("../document/sourceformat.h","SourceFormat::cellBreak","VarDecl","cellBreak")
    checked([n["value"] for n in walk(named) if n.get("kind")=="StringLiteral"]==['u"&#x2029;"'],
            "paragraph entity")
    coordinates(methods("editor/bodyowners.h","Logical::BodyOwners",{"cellParagraph":5})["cellParagraph"])
    owns=pairing(methods("document/sourceformat.h","SourceFormat::CellCode",{"CellCode":1,"end":1,"owns":2}))
    return program.replace("OWNERSHIP",owns)


program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender.

(* Reverse pass, keyed by exact run width. The paragraph rank counts
   unquoted markers to the right, not rendered line numbers. *)
Definition owns (same pairedHere:bool) := OWNERSHIP.
Record Tick := tick { width:nat; past:nat; para:nat }.
Definition followingHere id later :=
  match later with Some t=>Nat.eqb (para t) id | None=>false end.
Fixpoint byWidth runs : nat -> option (Tick*bool) :=
  match runs with
  | []=>fun _=>None
  | t::rest=>
    let prior:=byWidth rest in
    fun n=>if Nat.eqb n (width t) then
      Some (t,match prior n with Some (u,_)=>Nat.eqb (para u) (para t) | _=>false end)
      else prior n
  end.
Definition endpoint id n later :=
  match byWidth later n with
  | Some (t,paired)=>if owns (Nat.eqb (para t) id) paired then past t else 0
  | None=>0 end.

Fixpoint feeds (s:Text) :=
  match s with []=>0 | c::cs=>if Nat.eqb c LF then S (feeds cs) else feeds cs end.
Fixpoint lastStart (s:Text) at_ start :=
  match s with []=>start | c::cs=>lastStart cs (S at_) (if Nat.eqb c LF then S at_ else start) end.
Fixpoint nextStop (tail:Text) at_ :=
  match tail with []=>at_ | c::cs=>if Nat.eqb c LF then at_ else nextStop cs (S at_) end.
Fixpoint interval (parts:list Text) i start :=
  match parts,i with
  | [],_=>None
  | x::_,0=>Some (start,start+length x)
  | x::xs,S n=>interval xs n (start+length x+8)
  end.
Definition paragraphAt body parts offset :=
  if Nat.eqb (feeds body+1) (length parts) then
    let before:=firstn offset body in
    match interval parts (feeds before) 0 with
    | None=>None
    | Some raw=>Some (lastStart before 0 0,nextStop (skipn offset body) offset,raw)
    end
  else None.
"""
