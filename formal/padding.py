"""Lower the exclusive source cut for a populated final owner and for
an initial zero-width insertion. Keep the physical limit independent
of the amount of clipped display text."""
if __package__:
    from .frames import methods,init,expect,returned,arrow,expr,checked
    from .viewport import lower,walk
else:
    from frames import methods,init,expect,returned,arrow,expr,checked
    from viewport import lower,walk


def extract_padding():
    native=methods("editor/bodyowners.h","Logical::BodyOwners",
                   {"paddingStart":2,"bindLines":5,"bind":5})
    first,loop,exit_=native["paddingStart"]
    expect(init(first,"at"),("construct","int",("raw.size",)))
    cond,step=loop["inner"]
    op,low,scan=expr(cond)
    checked(op=="&&" and low==(">","at","lower"),"descending cut above minimum")
    expect(step,("--","at"))
    returned(exit_,"at")
    def predicate(tree):
        op,a,b=tree
        if op=="||":
            return f"(orb {predicate(a)} {predicate(b)})"
        checked(op=="operator==" and a==("operator[]","raw",("-","at","1")) and b.isdecimal(),
                "padding class from previous source unit")
        return f"(Nat.eqb unit {int(b)})"
    last=native["bindLines"][6]["inner"][-1]["inner"][-2]
    gate,clip=last["inner"]
    flags={ "delimiter":"fence","display":"display",
        ("==",arrow("left","last"),("raw.size",)):"rawEnd",
        ("==",arrow("right","last"),("body.size",)):"bodyEnd",
        ((("body.back",),"isSpace"),):"space","document":"attached",
        ("verbatim",("document.findBlock",arrow("right","first"))):"literal" }
    enabled=lower(expr(gate),flags)
    cut,assign=clip["inner"]
    expect(init(cut,"end"),("paddingStart","raw",arrow("left","first")))
    expect(assign["inner"][0],(">","end",arrow("left","first")))
    expect(assign["inner"][1],("=",arrow("left","last"),"end"))
    start=[r for r in walk(native["bind"][2]) if r.get("kind")=="CallExpr" and
           any(x.get("referencedDecl",{}).get("name")=="paddingStart" for x in walk(r))]
    checked(any(expr(c)==("paddingStart","source","0") for c in start),"same cut at first input")
    return f"""From Corelib Require Import Lists.ListDef.
Require Import EditRender Native.
Definition horizontal (unit:nat):={predicate(scan)}.
Definition narrow (fence display rawEnd bodyEnd space attached literal:bool):={enabled}.
Fixpoint scan (fuel lower:nat) (raw:Text) (at_:nat):nat:=
 match fuel with
 | O=>at_
 | S k=>if andb (Nat.ltb lower at_) (horizontal (get raw (at_-1)))
        then scan k lower raw (at_-1) else at_ end.
Definition initial (raw:Text):=scan (length raw) 0 raw (length raw).
Definition bound (raw:Text) low :=
 let edge:=scan (length raw) low raw (length raw) in
 if Nat.ltb low edge then edge else length raw.
"""
