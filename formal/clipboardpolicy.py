"""The body and source widgets select literal mode on the ordered
destination. The choice of public Markdown is constrained by the same
sequence of concrete table addresses, texts and object occurrences."""
if __package__:
    from .frames import methods,init,expect,early,returned,checked,expr,strip,arrow
    from .viewport import editor_declaration,lower,unique
else:
    from frames import methods,init,expect,early,returned,checked,expr,strip,arrow
    from viewport import editor_declaration,lower,unique


def extract_clipboard_policy():
    body=methods('editor/writingpage.h','WritingPage',
        dict(literalTarget=1,commitFragment=3,pasteLiteral=5,insertClipboard=4,pasteText=5,acceptsTableMime=3))
    raw=methods("editor/markdownsourceedit.h","MarkdownSourceEdit",dict(insertSource=3,literalTarget=1))
    extra=methods('editor/webcode.h','Markdown::WebCode',dict(sameContent=2,formatted=2))
    return render(body,raw,extra)


def ends(stmt):
    checked([(x["name"],expr(x["inner"][0])) for x in stmt["inner"]]==
            [("a",("c.selectionStart",)),("z",("c.selectionEnd",))],"ordered bounds")


def equality(name,fields):
    fn=editor_declaration("webcode.h","Markdown::WebCode::"+name+"::operator==",
                          "CXXMethodDecl","operator==",definition=True)
    term=None
    for field in fields:
        comparison="operator==" if field in ("data","alt","title") else "=="
        pair=(comparison,"this."+field,"other."+field)
        term=pair if term is None else ("&&",term,pair)
    returned(unique(fn["inner"][-1]["inner"]),term)


def render(body,raw,extra):
    expect(body["insertClipboard"][3]["inner"][0],("this.literalTarget","target"))
    expect(init(body["pasteText"][4],"literalCode"),("this.literalTarget","c"))
    checked(early(body["acceptsTableMime"][0],True)==("||",("==","mode","Plain"),
           ("this.literalTarget","target")),"table guard uses same range")
    complex_,preview,caret,span,first,group,other,each,fail=body["literalTarget"]
    checked(early(complex_,False)==("c.hasComplexSelection",) and early(preview,True)==("this.textOnly",),
            "preview and rectangular precedence")
    expect(caret["inner"][0],("!",("c.hasSelection",)))
    focus=lower(expr(caret["inner"][1]["inner"][0]),{("verbatim",("c.block",)):"literal",
           ((("this.currentCharFormat",),"isImageFormat"),):"picture",
           ((("this.currentCharFormat",),"fontFixedPitch"),):"fixed"})
    ends(span)
    expect(init(first,"b"),((("this.document",),"findBlock"),"a"))
    expect(group["inner"][0],("verbatim","b"))
    walk,done=group["inner"][1]["inner"]
    expect(walk["inner"][0],("<=",("+",("b.position",),("b.length",)),"z"))
    guard,advance=walk["inner"][1]["inner"]
    checked(early(guard,False)==("!",("sameVerbatim","b",("b.next",))),"same consecutive owner")
    expect(advance,("operator=","b",("b.next",)))
    returned(done,True)
    checked(early(other,False)==(">=","z",("+",("b.position",),("b.length",))),"no multiline span")
    expect(each["inner"][1]["inner"][0]["inner"][-1],("inlineCodeRanges","b"))
    checked(early(each["inner"][-1],True)==("inside","a","z","range.first","range.second"),"whole inline cut")
    returned(fail,False)
    m=body["commitFragment"]
    expect(init(m[3],"annotated"),("&&","structural","this.automaticReading"))
    expect(m[4]["inner"][1]["inner"][0]["inner"][0],"annotated")
    expect(strip(m[-1])["inner"][-1],"annotated")
    ends_,blocks,single,fence,multi=raw["literalTarget"]
    ends(ends_)
    checked([(x["name"],expr(x["inner"][0])) for x in blocks["inner"]]==
        [(n,((("this.document",),"findBlock"),p)) for n,p in (("first","a"),("last","z"))],"range blocks")
    expect(single["inner"][0],("operator==","first","last"))
    line=lower(expr(single["inner"][1]["inner"][0]),{("this.codeBlock","first"):"fenced",
         ("this.codeSpanAt.operator bool",):"indexed",
         ("operator()","this.codeSpanAt","first",("-","a",("first.position",)),
              ("-","z",("first.position",))):"inside"})
    expect(init(fence,"fence"),("this.surface.sourceFence","first"))
    region=lower(expr(multi["inner"][0]),{("fence.operator bool",):"known",
        (arrow("fence","contains"),("first.blockNumber",)):"left",
        (arrow("fence","contains"),("last.blockNumber",)):"right",
        (arrow("fence","closer"),("last.blockNumber",)):"closing"})
    expect(init(raw["insertSource"][5],"literal"),("this.literalTarget",("this.textCursor",)))
    equality("Field",("grid","row","column"))
    offered=extra["formatted"]
    checked(early(offered[5],"markdown")==("&&",("&&",("blocks.isEmpty",),("!",("math.hasSources",))),
                  ("!",("structured","html"))),"only unstructured alternatives bypass projection")
    checked(early(offered[8],("defaultValue","QString"))==("!",("materialize","incoming","html","blocks")),
            "preserve protected HTML roles before preference")
    expect(offered[9],("math.restore","incoming",("&","parsed"),True))
    checked(early(offered[11],("defaultValue","QString"))==("!",("sameContent","incoming","parsed")),
            "projections have to agree on content")
    grid,_,start,compare,result=extra["sameContent"]
    checked(early(grid,False)==("!",("sameGrids",("&","a"),("&","b"),False)),
            "compare every frame before matching block addresses")
    checked([(x["name"],expr(x["inner"][0])) for x in start["inner"]]==[("l",("a.begin",)),("r",("b.begin",))],
            "whole content comparison")
    expect(compare["inner"][0],("&&",("l.isValid",),("r.isValid",)))
    test,advanceL,advanceR=compare["inner"][1]["inner"]
    reject=lower(early(test,False),{
        ("operator==",("x.locate","l"),("y.locate","r")):"(ClipboardTransferProgram.address (home l) (home r))",
        ("sameRow","l","r",True):"(SemanticProgram.nativeMatch (content l) (content r))"})
    expect(advanceL,("operator=","l",("l.next",)))
    expect(advanceR,("operator=","r",("r.next",)))
    returned(result,("&&",("!",("l.isValid",)),("!",("r.isValid",))))
    return PROGRAM%(focus,line,region,reject)


PROGRAM="""From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel.
Require ScopeProgram ClipboardTransferProgram SemanticProgram.
Definition atCaret (literal picture fixed:bool):=%s.
Definition single (fenced indexed inside:bool):=%s.
Definition across (known left right closing:bool):=%s.
Fixpoint through z (edges:list (nat*bool)):=
 match edges with []=>true |(stop,same)::rest=>
 if Nat.leb stop z then andb same (through z rest) else true end.
Fixpoint within a z (ranges:list (nat*nat)):=
 match ranges with []=>false |(lo,hi)::rest=>
 orb (ScopeProgram.inside a z lo hi) (within a z rest) end.
Record Host:=host {rectangle:bool; preview:bool; literal:bool; image:bool; fixed:bool;
 firstEnd:nat; edges:list (nat*bool); ranges:list (nat*nat)}.
Definition bodyMode h a z:=
 if rectangle h then false else if preview h then true else
 if Nat.eqb a z then atCaret (literal h) (image h) (fixed h)
 else if literal h then through z (edges h)
 else if Nat.leb (firstEnd h) z then false else within a z (ranges h).
Definition ordered {A:Type} (read:nat->nat->A) i j:=read (lowerEdge i j) (upperEdge i j).

Record Row:=row {home:ClipboardTransferProgram.Field; content:SemanticProgram.ObservedRow}.
Definition disagrees l r:=%s.
Fixpoint sameContent xs ys:=match xs,ys with
 | [],[]=>true|l::t,r::u=>if disagrees l r then false else sameContent t u
 | _,_=>false end.
"""
