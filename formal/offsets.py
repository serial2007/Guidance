"""Extract the production QList<int> instantiation, including loop bounds."""
if __package__:
    from .viewport import checked, editor_declaration, expr, unique
else:
    from viewport import checked, editor_declaration, expr, unique


def denied(stmt):
    cond, failure = stmt["inner"]
    checked(stmt["kind"] == "IfStmt" and failure["kind"] == "ReturnStmt"
            and expr(failure["inner"][0]) == ("-", "1"), "invalid projection")
    return expr(cond)


def initial(stmt):
    v, = stmt["inner"]
    return v["name"], expr(v["inner"][0])


def access(index):
    return ("operator[]", "offsets", index)


def extract_offsets():
    template = editor_declaration("../document/sourceformat.h", "SourceFormat::CursorMap::literal",
                                  "FunctionTemplateDecl", "literal")
    concrete = unique(f for f in template["inner"] if f["kind"] == "CXXMethodDecl"
                      and f["type"]["qualType"].startswith("int (const QList<int> &"))
    block = unique(x for x in concrete["inner"] if x["kind"] == "CompoundStmt")
    limit, valid, start, edge, fits, loop, neighbours, done = block["inner"]
    checked(initial(limit) == ("limit", ("max",)) and initial(start) == ("start", "0"), "integer limits")
    checks = []
    head = denied(valid)
    while head[0] == "||":
        _, head, test = head
        checks.insert(0, test)
    checked([head, *checks] == [
        ("<=", "visible", "0"), (">", "visible", "limit"),
        ("<", "raw", "0"), (">", "raw", "limit"),
        ("!=", ("construct", "qsizetype", ("offsets.size",)), "visible"),
        ("!", ("permits", "0", "visible", "pos", "count"))], "map and selection bounds")
    at_end, last, inside = edge["inner"]
    read, check, after = last["inner"]
    checked(expr(at_end) == ("==", "pos", "visible") and
            initial(read) == ("last", access(("-", "pos", "1"))) and
            denied(check) == ("||", ("<", "last", "0"), (">=", "last", "raw")) and
            expr(after) == ("=", "start", ("+", "last", "1")) and
            list(map(expr, inside["inner"])) == [("=", "start", access("pos"))], "origin")
    checked(denied(fits) == ("!", ("permits", "0", "raw", "start", "count")), "raw extent")
    begin, empty, test, step, body = loop["inner"]
    checked(loop["kind"] == "ForStmt" and not empty and initial(begin) == ("j", "0") and
            expr(test) == ("<", "j", "count") and expr(step) == ("++", "j") and
            denied(body) == ("!=", access(("+", "pos", "j")), ("+", "start", "j")), "literal offsets")
    mode, around = neighbours["inner"]
    l, r = around["inner"]
    checked(expr(mode) == ("==", "edges", "Adjacent") and denied(l) ==
            ("&&", "pos", ("||", ("!", "start"),
                ("!=", access(("-", "pos", "1")), ("-", "start", "1")))) and
            denied(r) == ("&&", ("<", ("+", "pos", "count"), "visible"),
                          ("!=", access(("+", "pos", "count")), ("+", "start", "count"))) and
            done["kind"] == "ReturnStmt" and expr(done["inner"][0]) == "start", "literal seams")
    return """Require Import Kernel LiteralSpan.
Fixpoint nativeScan xs pos count start j :=
  match count with
  | 0 => true
  | S n => if atSource xs (pos+j) (start+j)
           then nativeScan xs pos n start (S j) else false
  end.
Definition nativeStart xs visible raw pos :=
  if Nat.eqb pos visible then
    match readOffset xs (pos-1) with
    | Some last => if Nat.ltb last raw then Some (S last) else None
    | None => None end
  else readOffset xs pos.
Definition nativeLiteral xs limit visible raw offset count (strict:bool) :=
  match visible,raw,offset,count with
  | Some v, Some r, Some i, Some n =>
    if Nat.eqb v 0 then None else
    if Nat.ltb limit v then None else
    if Nat.ltb limit r then None else
    if Nat.eqb (length xs) v then
      if permits 0 v i n then
        match nativeStart xs v r i with
        | None => None
        | Some a =>
          if permits 0 r a n then
            if nativeScan xs i n a 0 then
              if strict then
                if match i with
                   | 0=>true
                   | S p=>if Nat.eqb a 0 then false else atSource xs p (a-1)
                   end then
                  if Nat.ltb (i+n) v then
                    if atSource xs (i+n) (a+n) then Some a else None
                  else Some a
                else None
              else Some a
            else None
          else None
        end
      else None
    else None
  | _,_,_,_ => None
  end.
"""
