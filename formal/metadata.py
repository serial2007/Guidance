"""Import the historical record scanner and the two ordered searches.

We use the QList specializations from edit.cpp. No example JSON or
concrete source document enters the generated program.
"""
import json
import shlex
import subprocess
if __package__:
    from .native import checked, CLANG, ROOT
    from .viewport import expr, unique, strip, editor_declaration
else:
    from native import checked, CLANG, ROOT
    from viewport import expr, unique, strip, editor_declaration


def definition(name):
    flags = shlex.split(subprocess.check_output(["pkg-config", "--cflags", "Qt6Widgets", "Qt6Network",
                        "Qt6Svg", "Qt6PrintSupport", "Qt6Concurrent"], text=True))
    raw = subprocess.check_output([
        *CLANG, "-fsyntax-only", "-I", str(ROOT/"src"), *flags, "-Xclang", "-ast-dump=json",
        "-Xclang", "-ast-dump-filter="+name, str(ROOT/"src/document/edit.cpp")], text=True)
    while raw.strip():
        n, stop = json.JSONDecoder().raw_decode(raw.lstrip())
        if n.get("completeDefinition") or n.get("kind") == "NamespaceDecl":
            return n
        raw = raw.lstrip()[stop:]
    raise ValueError(name)


def body(f):
    return unique(n for n in f["inner"] if n["kind"]=="CompoundStmt")["inner"]


def member(t, name):
    return unique(n for n in t["inner"] if n.get("name")==name)


def returned(stmt):
    checked(stmt["kind"] == "ReturnStmt", "return")
    return expr(stmt["inner"][0])


def local(n, name):
    var, = n["inner"]
    checked(var["name"] == name, name)
    return strip(var["inner"][0])


def import_fields(record):
    checked(expr(member(record,"mode")["inner"][0]) == "Outside" and
            expr(member(record,"depth")["inner"][0]) == "0", "initial scanner state")
    sep, = body(member(record,"separator"))
    checked(returned(sep)==("&&", ("&&", ("==","this.mode","Outside"), ("==","this.depth","0")),
                            ("==","ch","44")), "outside top-level separator")
    step,success = body(member(record,"advance"))
    checked(returned(success) is True, "advance result")
    guard, escape, otherwise = step["inner"]
    quoted, block, normal = otherwise["inner"]
    checked(expr(guard)==("==","this.mode","Escaped") and expr(escape)==("=","this.mode","Quoted")
            and expr(quoted)==("==","this.mode","Quoted"), "quoted text")
    def condition(term):
        if term[0]=="||":
            return f"(orb {condition(term[1])} {condition(term[2])})"
        checked(term[:2]==("==","ch") and term[2].isdigit(),"code unit")
        return f"(Nat.eqb x {term[2]})"
    closer = normal["inner"][2]["inner"][2]
    test, close = closer["inner"]
    underflow, decrease = close["inner"]
    checked(expr(underflow["inner"][0]) == ("!", "this.depth") and
            returned(underflow["inner"][1]) is False and expr(decrease) == ("--","this.depth"),
            "an unmatched closer cannot wrap")
    blocked = condition(expr(test))
    def action(n):
        if n is close:
            return "(Outside,d-1)"
        if n["kind"]=="IfStmt":
            test, yes, *no = n["inner"]
            other = action(no[0]) if no else 's'
            return f"(if {condition(expr(test))} then {action(yes)} else {other})"
        e = expr(n)
        if e[:2] == ("=", "this.mode"):
            checked(e[2] in ("Quoted","Escaped","Outside"),"lexical mode")
            return f"({e[2]},d)"
        return {("++","this.depth"):"(Outside,S d)",("--","this.depth"):"(Outside,d-1)"}[e]
    single, = block["inner"]
    return f"""Inductive Mode := Outside | Quoted | Escaped.
Definition Scanner := (Mode*nat)%type.
Definition top : Scanner := (Outside,0).
Definition comma (s:Scanner) x :=
  match s with (Outside,0)=>Nat.eqb x 44 | _=>false end.
Definition underflow (s:Scanner) x :=
  match s with (Outside,0)=>{blocked} | _=>false end.
Definition next (s:Scanner) x : Scanner :=
  let '(mode,d):=s in
  match mode with
  | Escaped => (Quoted,d)
  | Quoted => {action(single)}
  | Outside => {action(normal)}
  end.
"""


def ordered_index(var, name, container, predicate):
    fun, size, closure = local(var,name)["inner"]
    checked(expr(fun)=="partition" and expr(size)==("construct","int",(container+".size",)), name)
    ret, = body(closure)
    checked(returned(ret)==predicate, name+" predicate")


def import_search(ns):
    generic = next(x for x in member(ns,"partition")["inner"] if x["kind"]=="FunctionDecl")
    init, loop, result = body(generic)
    begin, end = init["inner"]
    test, steps = loop["inner"]
    pivot, choose = steps["inner"]
    checked([(x["name"],expr(x["inner"][0])) for x in (begin,end)] == [("first","0"),("end","size")]
            and loop["kind"]=="WhileStmt" and expr(test)==("<","first","end") and
            expr(local(pivot,"mid"))==("+","first",("/",("-","end","first"),"2")) and
            tuple(map(expr,choose["inner"])) == (("accepted","mid"), ("=","first",("+","mid","1")),
                ("=","end","mid")) and returned(result)=="first","binary search")
    def concrete(name):
        return body(unique(x for x in member(ns,name)["inner"] if x["kind"]=="FunctionDecl"
                           and "QList<" in x["type"]["qualType"]))
    reject, find, resolved = concrete("owner")
    checked(expr(reject["inner"][0]) == ("<","original","0") and returned(reject["inner"][1])==("-","1"),
            "missing origin")
    ordered_index(find,"first","positions",("<",("operator[]","positions","i"),"original"))
    checked(returned(resolved)==("if",("&&",("<","first",("construct","int",("positions.size",))),
            ("==",("operator[]","positions","first"),"original")),"first",("-","1")),"exact match")
    invalid, cut, crosses, no_earlier, last, distance, old, finish = concrete("original")
    checked(expr(invalid["inner"][0])==("||",("||",("<","pos","0"),("<=","width","0")),
            (">","width",("-",("max",),"pos"))) and returned(invalid["inner"][1])==("-","1"),"span size")
    ordered_index(cut,"lo","changes",("<=",(("operator[]","changes","i"),"after"),"pos"))
    checked(expr(crosses["inner"][0])==("&&",("<","lo",("construct","int",("changes.size",))),
            ("<",(("operator[]","changes","lo"),"after"),("+","pos","width"))) and
            returned(crosses["inner"][1])==("-","1") and expr(no_earlier["inner"][0])==("!","lo") and
            returned(no_earlier["inner"][1])=="pos", "next change and initial run")
    checked(expr(local(last,"c"))==("operator[]","changes",("-","lo","1")) and
            expr(local(distance,"tail"))==("-",("-",("construct","std::int64_t","pos"),"c.after"),"c.added") and
            expr(local(old,"at"))==("+",("+",("construct","std::int64_t","c.before"),"c.removed"),"tail") and
            returned(finish)==("if",("||",("||",("<","tail","0"),("<","at","0")),
               (">","at",("-",("max",),"width"))),("-","1"),("construct","int","at")), "original coordinate")
    find, field = concrete("inherit")
    checked(expr(local(find,"index"))==("owner","positions",("original","changes","pos","default")) and
            returned(field)==("if",("||",("<","index","0"),("!=",("positions.size",),("values.size",))),
               "empty",("operator[]","values","index")),"no positional fallback")
    return """Fixpoint partition (accept:nat->bool) fuel lo hi : option nat :=
  match fuel with
  | 0=>None
  | S k =>
    if Nat.ltb lo hi then
      let mid:=lo+Nat.div2 (hi-lo) in
      if accept mid then partition accept k (S mid) hi
      else partition accept k lo mid
    else Some lo
  end.
Definition nearChange pos width next :=
  match next with None=>false | Some offset=>Nat.ltb offset (pos+width) end.
Definition originalFrom pos width limit oldEnd newEnd :=
  if Nat.ltb pos newEnd then None else
  let at_:=oldEnd+(pos-newEnd) in
  if Nat.leb (at_+width) limit then Some at_ else None.
"""


def extract_metadata():
    return import_fields(definition("FieldScanner")) + import_search(definition("SourceEdit::Ownership"))


def field_ranges(fn):
    data, shape, result, reserve, scanner, start, end, loop, complete, final, done = body(fn)
    empty = ("defaultValue","QList<SourceEdit::Grant>")
    def guard(n):
        condition,exit_ = n["inner"]
        checked(n["kind"]=="IfStmt" and returned(exit_)==empty, "no partial array")
        return expr(condition)
    checked(expr(local(data,"data"))==("fromJson",("text.toUtf8",),"default") and
            guard(shape)==("||",("||",("!","expected"),("!",("data.isArray",))),
               ("!=",((("data.array",),"size"),),"expected")), "array arity")
    checked(expr(local(result,"result"))==empty and expr(reserve)==("result.reserve","expected")
            and expr(local(scanner,"scanner"))==("defaultValue","FieldScanner"),"start of scan")
    initial,_,bound,step,iterate=loop["inner"]
    checked(expr(local(start,"start"))=="1" and expr(local(end,"end"))==("-",("text.size",),"1")
            and expr(local(initial,"i"))=="start" and expr(bound)==("<","i","end") and
            expr(step)==("++","i"),"interior only")
    checked(all(item["inner"][0]["type"]["qualType"].replace("const ","")=="qsizetype"
                for item in [start,end,initial]), "native field offsets")
    unit, separator, advance=iterate["inner"]
    checked(expr(local(unit,"ch"))==((("operator[]","text","i"),"unicode"),) and
            expr(separator["inner"][0])==("scanner.separator","ch") and
            list(map(expr,separator["inner"][1]["inner"]))==
                [("result.append",("fields","start","i")),("=","start",("+","i","1"))] and
            guard(advance)==("!",("scanner.advance","ch")), "consume and remember raw fields")
    checked(guard(complete)==("||",("!=","scanner.mode","Outside"),("!=","scanner.depth","0")) and
            expr(final)==("result.append",("fields","start","end")) and
            returned(done)==("if",("==",("result.size",),"expected"),"result",("rect",)),
            "closed scanner and exact number of positions")
    return """From Corelib Require Import Lists.ListDef.
Require Import EditRender Metadata.
Definition ended s:=match s with (Outside,0)=>true|_=>false end.
Fixpoint slices (s:Scanner) start i (xs:Text) : option (list (nat*nat)) :=
 match xs with
 | []=>if ended s then Some [(start,i)] else None
 | c::t=>if underflow s c then None else
    if comma s c then option_map (cons (start,i)) (slices (next s c) (S i) (S i) t)
    else slices (next s c) start (S i) t
 end.
Definition fields expected isArray count xs :=
 if andb (andb (negb (Nat.eqb expected 0)) isArray) (Nat.eqb count expected) then
 match slices top 1 1 xs with
 | None=>None
 | Some rs=>if Nat.eqb (length rs) expected then Some rs else None end
 else None.
"""


def extract_field_ranges():
    fn=editor_declaration("../document/edit.cpp","(anonymous namespace)::fields",
                          "FunctionDecl","fields",definition=True)
    return field_ranges(fn)
