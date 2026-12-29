"""Validate the cursor projection actually used for changes in a raw pane."""
if __package__:
    from .viewport import editor_declaration, checked, expr, unique
else:
    from viewport import editor_declaration, checked, expr, unique


def body(fn):
    return unique(n for n in fn["inner"] if n["kind"] == "CompoundStmt")["inner"]


def init(stmt):
    var, = stmt["inner"]
    return expr(var["inner"][0])


def extract_projection():
    header = "../document/sourceedit.h"
    cursor = editor_declaration(header, "SourceEdit::SourceOffsets", "ClassTemplateDecl", "SourceOffsets")
    project = editor_declaration(header, "SourceEdit::project", "FunctionDecl", "project")
    concrete = unique(x for x in cursor["inner"] if x.get("completeDefinition")
                      and x["inner"][0].get("type",{}).get("qualType")=="QList<TextDiff::Change>::const_iterator")
    loop, ret = body(unique(x for x in concrete["inner"] if x.get("name") == "locate"))
    cond, steps = loop["inner"]
    read, stop, crossing, shift, inc = steps["inner"]
    checked(loop["kind"]=="WhileStmt" and expr(cond)==("operator!=","this.next","this.end")
            and init(read)==("operator*","this.next"), "projection input")
    checked(expr(stop["inner"][0])==("||", (">","s.before","pos"),
            ("&&", ("==","s.before","pos"), ("||",("!","start"),"s.removed")))
            and stop["inner"][1]["kind"]=="BreakStmt", "endpoint affinity")
    checked(expr(crossing["inner"][0]) == (">","s.removed",("-","pos","s.before")) and
            expr(crossing["inner"][1]["inner"][0]) == ("-","1"), "interior boundary")
    checked(expr(shift)==("=","this.shift",("-",
            ("-",("+",("construct","qsizetype","s.after"),"s.added"),"s.before"),"s.removed"))
            and expr(inc)==("operator++","this.next")
            and expr(ret["inner"][0])==("+","pos","this.shift"),"advance before locating next boundary")
    identity, spelling, offsets, builder, visits, finish = body(project)
    checked(expr(identity["inner"][0])==("operator==","before","after") and
            expr(identity["inner"][1]["inner"][0])=="source" and
            init(spelling)==("changes","before","source") and
            tuple(map(expr, offsets["inner"][0]["inner"][0]["inner"]))==
            (("spelling.cbegin",),("spelling.cend",)) and init(builder)=="source",
            "projection origin")
    checked(init(visits["inner"][1])==("changes","before","after"), "actual logical changes")
    start, end, guard = visits["inner"][-1]["inner"]
    checked(init(start)==("offsets.locate","edit.before",("!=","edit.before",("before.size",))) and
            init(end)==("if","edit.removed",
               ("offsets.locate",("+",("construct","qsizetype","edit.before"),"edit.removed"),False),
               "start"),"source interval")
    checked(expr(guard["inner"][0])==("||",("||",("<","start","0"),("<","end","start")),
            ("!",("transaction.replace","start",("-","end","start"),
                  ((("construct","QStringView","after"),"sliced"),"edit.after","edit.added"),"default"))) and
            expr(guard["inner"][1]["inner"][0])==("defaultValue","std::optional<QString>") and
            expr(finish["inner"][0])==((("move","transaction"),"commit"),),"bounded publication")
    # (x,y) is the most recently consumed pair of end offsets. Keeping
    # them separately represents the signed C++ shift y-x without wrap.
    return """From Corelib Require Import Lists.ListDef.
Require Import EditRender Native Pieces.
Fixpoint locate (ds:list Delta) x y pos start :=
  match ds with
  | []=>Some ([],x,y,y+(pos-x))
  | None::_=>None
  | Some (a,b,n,k)::rest=>
    if orb (Nat.ltb pos a) (andb (Nat.eqb a pos) (orb (negb start) (negb (Nat.eqb n 0))))
    then Some (ds,x,y,y+(pos-x))
    else if Nat.ltb (pos-a) n then None
         else locate rest (a+n) (b+k) pos start
  end.
Definition window ds x y i n starts :=
  match locate ds x y i starts with
  | None=>None
  | Some (tail,a,b,pos)=>
    if Nat.eqb n 0 then Some (tail,a,b,pos,0)
    else match locate tail a b (i+n) false with
      | None=>None
      | Some (rest,u,v,z)=>
        if Nat.ltb z pos then None else Some (rest,u,v,pos,z-pos)
      end
  end.
Fixpoint projected src output oldLength (edits:list Delta) ds x y acc :=
  match edits with
  | []=>nativeCommit src acc
  | None::_=>None
  | Some (i,j,n,k)::rest=>
    match window ds x y i n (negb (Nat.eqb i oldLength)) with
    | None=>None
    | Some (tail,u,v,at_,count)=>
      projected src output oldLength rest tail u v
        (nativeReplace src acc (Some at_) (Some count) (selected output j k))
    end
  end.
"""
