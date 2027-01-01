"""Lower the MD4C byte stream receiver. Parser recognition stays external.
Pointers in the input are reported as unsigned offsets from bytes.data().
Synthetic addresses remain out of range under the input-buffer contract.
"""
if __package__:
    from .frames import methods,expect,init,returned,early
    from .viewport import expr,strip,unique,walk,checked
    from .inlinescope import check_span
else:
    from frames import methods,expect,init,returned,early
    from viewport import expr,strip,unique,walk,checked
    from inlinescope import check_span


def lower(m):
    returned(unique(m["opaque"]),("||",("||",("==","span","MD_SPAN_A"),
             ("==","span","MD_SPAN_IMG")),("==","span","MD_SPAN_CODE")))
    def row(p):
        return ("this.rows.append",("construct","Row",("fields",p,*("fieldDefault",)*8)))
    first,loop=m["InlineRows"][:2]
    expect(first,row("0"))
    begin,_,cond,advance,action=loop["inner"]
    expect(init(begin,"i"),"0")
    expect(cond,("<","i",("this.bytes.size",)))
    expect(advance,("++","i"))
    expect(action["inner"][0],("==",("operator[]","this.bytes","i"),"10"))
    expect(action["inner"][1],row(("+","i","1")))
    calls=m["text"]
    pointer=init(calls[1],"offset")
    checked(pointer.get("opcode")=="-" and pointer["type"]["qualType"]=="std::uintptr_t","unsigned address difference")
    for cast,val in zip(pointer["inner"],("p",("this.bytes.data",))):
        checked(cast["kind"]=="CXXReinterpretCastExpr","byte address")
        expect(unique(cast["inner"]),val)
    checked(early(calls[2],None)==("!",("addressed","offset","count",("this.bytes.size",))),"bounded event")
    expect(init(calls[3],"point"),("construct","qsizetype","offset"))
    rewind,scan=calls[4:6]
    expect(rewind["inner"][0],("<","point",(("this.rows.at","this.row"),"first")))
    assign=strip(rewind["inner"][1])
    expect(assign["inner"][0],"this.row")
    diff=strip(assign["inner"][1])
    checked(assign["opcode"]=="=" and diff["opcode"]=="-","predecessor rank")
    expect(diff["inner"][1],"1")
    minus,search,start=strip(diff["inner"][0])["inner"]
    expect(minus,"operator-")
    expect(start,("this.rows.cbegin",))
    op,l,r,p,order=strip(search)["inner"]
    checked(list(map(expr,(op,l,r,p)))==["upper_bound",("this.rows.cbegin",),("this.rows.cend",),"point"],
            "absolute predecessor query")
    returned(unique(strip(order)["inner"][-1]["inner"]),("<","pos","r.first"))
    next_=("+","this.row","1")
    more=("<",next_,("this.rows.size",))
    after=(("this.rows.at",next_),"first")
    expect(scan["inner"][0],("&&",more,("<=",after,"point")))
    expect(scan["inner"][1],("++","this.row"))
    expect(init(calls[7],"end"),("if",more,("-",after,"1"),("this.bytes.size",)))
    checked(early(calls[8],None)==("!",("inRow","target.first","end","point")),"source unit")
    expect(calls[12],("=","target.ink",True))
    return program


def extract_callbacks():
    m=methods("document/inlinescope.h","Markdown::InlineRows",dict(InlineRows=2,text=3,opaque=1,close=0,
              damage=2,include=1))
    check_span(m)
    return lower(m)


program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender InlineProgram.
Require ReferenceProgram.
Inductive SpanKind := Anchor | Image | InlineCode | Other.
Inductive TextRole := NormalText | CodeText | EntityText | HtmlText | OtherText.
Definition isCode t := match t with CodeText=>true | _=>false end.
Inductive Event :=
 | DocumentEdge | BlockEdge | Enter (k:SpanKind) | Leave (k:SpanKind)
 | Break (soft:bool) | Characters (kind:TextRole) (point size:nat).
Record Reply := parsedEvents {ok:bool; delivered:list Event}.
Definition Reader := Text -> Reply.
Definition opaque k:=match k with Other=>false|_=>true end.
Definition callback e :=
 match e with
 | DocumentEdge=>ReferenceProgram.Document
 | BlockEdge=>ReferenceProgram.OtherBlock
 | Enter _ | Leave _=>ReferenceProgram.Span
 | _=>ReferenceProgram.Characters end.
Record Report := report {
 offset:nat; count:nat; rowBegin:nat; rowEnd:nat;
 codeText:bool; nested:bool; slashBefore:bool
}.
(* A row starts at zero or just after LF. The LF itself has no owner. *)
Fixpoint starts pos (bs:Text) :=
 match bs with []=>[] | c::t=>if Nat.eqb c LF then S pos::starts (S pos) t
                              else starts (S pos) t end.
Fixpoint rowAt p first total (later:list nat) :=
 match later with
 | []=>(first,total)
 | x::xs=>if Nat.leb x p then rowAt p x total xs else (first,x-1)
 end.
Definition preceding (bs:Text) p :=
 match skipn (p-1) bs with []=>false | c::_=>Nat.eqb c 92 end.
Definition receive bs depth code p n :=
 let '(a,z):=rowAt p 0 (length bs) (starts 0 bs) in
 if accepted p n (length bs) a z then
 Some (report p n a z (isCode code) (Nat.ltb 0 depth) (andb (Nat.ltb a p) (preceding bs p)))
 else None.
Fixpoint captureEvents bs depth es :=
 match es with
 | []=>[]
 | Enter k::t=>captureEvents bs (if opaque k then S depth else depth) t
 | Leave k::t=>captureEvents bs (if opaque k then Nat.pred depth else depth) t
 | Characters code p n::t=>
   let rest:=captureEvents bs depth t in
   match receive bs depth code p n with None=>rest | Some r=>r::rest end
 | _::t=>captureEvents bs depth t end.
Fixpoint fits bits n :=
 match bits with 0=>Nat.eqb n 0|S k=>fits k (Nat.div2 n) end.
Definition parse (read:Reader) bs :=
 if fits 32 (length bs) then read bs else parsedEvents false [].
Definition collect read bs:=captureEvents bs 0 (delivered (parse read bs)).
"""
