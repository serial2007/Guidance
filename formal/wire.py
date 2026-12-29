"""Project the physical file cursor and line-break writer from C++17."""
if __package__:
    from .viewport import editor_declaration, expr, unique, strip, walk, checked
else:
    from viewport import editor_declaration, expr, unique, strip, walk, checked


def operations(record, name):
    f = unique(n for n in record["inner"] if n.get("name")==name)
    return unique(b for b in f["inner"] if b["kind"]=="CompoundStmt")["inner"]


def failed(stmt):
    test, ret = stmt["inner"]
    checked(stmt["kind"]=="IfStmt" and ret["kind"]=="ReturnStmt" and expr(ret["inner"][0])==("-","1"),
            "offset rejection")
    return expr(test)


def local(stmt, name):
    v, = stmt["inner"]
    checked(v["name"]==name, name)
    return expr(v["inner"][0])


def extract_wire():
    raw = editor_declaration("../document/sourceedit.h","SourceEdit::RawOffsets","CXXRecordDecl","RawOffsets")
    emit = editor_declaration("../document/sourceedit.h","SourceEdit::PhysicalText","CXXRecordDecl","PhysicalText")
    pre, start, loop, pos, normalized, success = operations(raw,"advance")
    checked(failed(pre)==("||", ("<","target","this.normalized"),
            (">",("-","target","this.normalized"),("-",("this.raw.size",),"this.pos"))) and
            local(start,"next")=="this.pos", "cursor bound")
    begin, empty, keep, step, body = loop["inner"]
    checked(loop["kind"]=="ForStmt" and not empty and local(begin,"i")=="this.normalized" and
            expr(keep)==("<","i","target") and expr(step)==("++","i"), "logical extent")
    end, pair = body["inner"]
    guard, extra = pair["inner"]
    inc = unique(n for n in walk(guard) if n.get("opcode")=="++")
    checked(failed(end)==("==","next",("this.raw.size",)) and inc["isPostfix"] and
            expr(guard)==("&&",("&&",("operator==",("operator[]","this.raw",("++","next")),"13"),
                             ("<","next",("this.raw.size",))),
                         ("operator==", ("operator[]","this.raw","next"),"10"))
            and expr(extra)==("++","next"), "CRLF width and bounds")
    checked(expr(pos)==("=","this.pos","next") and expr(normalized)==("=","this.normalized","target")
            and expr(success["inner"][0])=="this.pos", "cursor publication")
    join, copy = operations(emit,"append")
    checked(tuple(map(expr,join["inner"])) == (("&&", ("this.out.endsWith","13","default"),
            ("fragment.startsWith","10")), ("operator+=","this.out","10"))
            and expr(copy)==("operator+=","this.out","fragment"), "only the CR/LF seam")
    zero, first, last, check, capture = operations(emit,"keep")
    checked(expr(zero["inner"][0])==("!","size") and zero["inner"][1]["kind"]=="ReturnStmt" and
            local(first,"begin")==("this.offsets.advance","at") and
            local(last,"end")==("this.offsets.advance",("+",("construct","qsizetype","at"),"size"))
            and check["kind"]=="CXXStaticCastExpr" and
            expr(capture)==("this.append", ("this.raw.sliced","begin",("-","end","begin"))),
            "retain the physical slice")
    mode, append = operations(emit,"write")
    cond, expand = mode["inner"]
    method, before, after, default = strip(expand)["inner"]
    def literal(n):
        return unique(x for x in walk(n) if x.get("kind")=="StringLiteral")["value"]
    checked(expr(cond)=="this.crlf" and expr(method)=="value.replace" and
            (literal(before),literal(after))==('"\\n"','"\\r\\n"') and expr(default)=="default" and
            expr(append)==("this.append","value"), "new line spelling")
    finish, = operations(emit,"finish")
    checked(expr(finish["inner"][0])==("move","this.out"),"physical result")
    return """From Corelib Require Import Lists.ListDef.
Require Import EditRender.
Definition CR:=13.
Fixpoint lastCr (s:Text) :=
  match s with []=>false | x::rest=>match rest with []=>Nat.eqb x CR | _=>lastCr rest end end.
Definition startsLf (s:Text) := match s with []=>false | x::_=>Nat.eqb x LF end.
Definition seam a b := if andb (lastCr a) (startsLf b) then [LF] else [].
Definition concatenate a b := a++seam a b++b.
Definition encodeBreaks (windows:bool) (s:Text) :=
  flat_map (fun x=>if andb windows (Nat.eqb x LF) then CR::[LF] else [x]) s.
Definition consume (s:Text) : Text*Text :=
  match s with
  | []=>([],[])
  | x::tail=>if andb (Nat.eqb x CR) (startsLf tail)
              then ([CR]++[LF],skipn 1 tail) else ([x],tail)
  end.
Fixpoint tryAdvance (raw:Text) n :=
  match n,raw with
  | 0,_=>Some ([],raw)
  | S _,[]=>None
  | S k,_=>
     let '(one,rest):=consume raw in
     match tryAdvance rest k with
     | Some (kept,tail)=>Some (one++kept,tail)
     | None=>None end
  end.
Definition seek (raw:Text) current target :=
  if orb (Nat.ltb target current) (Nat.ltb (length raw) (target-current)) then None
  else tryAdvance raw (target-current).
"""


def extract_signature():
    # Clang prints the byte literals in octal. Read both the compared
    # prefix and the emitted prefix from the actual QByteArray operations.
    import ast
    helper = editor_declaration("../document/editversion.h","SourceEdit::utf8Document",
                                "FunctionDecl","utf8Document")
    branch, done = unique(n for n in helper["inner"] if n["kind"]=="CompoundStmt")["inner"]
    condition, write = branch["inner"]
    request, already = condition["inner"]
    check, marker = strip(already)["inner"]
    prepend, prefix, size = strip(write)["inner"]
    checked(condition["opcode"]=="||" and expr(request)=="bom" and
            expr(check)=="content.startsWith" and expr(prepend)=="content.prepend"
            and expr(done["inner"][0])=="content", "UTF-8 signature gate")
    def octets(arg):
        literal = unique(s for s in walk(arg) if s.get("kind")=="StringLiteral")
        return ast.literal_eval("b"+literal["value"])
    old, new = octets(marker), octets(prefix)
    checked(len(old)==len(new)==int(expr(size))==3 and b"\0" not in old, "header length")
    def words(seq):
        return "::".join("x%02x"%b for b in seq)
    return f"""From Corelib Require Import Init.Byte Lists.ListDef.
Require Import EditRender.
Definition signature := {words(new)}::[].
Definition signed (b:list byte) :=
  match b with {words(old)}::_=>true | _=>false end.
Definition protect requested (b:list byte) :=
  if orb requested (signed b) then signature++b else b.
"""
