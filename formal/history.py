"""Translate the common pop/push primitive, with preparation as an input.

The head of a logical history is the last element of the C++ stack.
The target is passed to prepare before either stack changes. Individual
preparers still have to prove what state and inverse they construct.
"""
if __package__:
    from .native import checked, returned
    from .viewport import editor_declaration, strip
else:
    from native import checked, returned
    from viewport import editor_declaration, strip


def expression(node):
    n = strip(node)
    if n["kind"] == "DeclRefExpr":
        return n["referencedDecl"]["name"]
    if n["kind"] == "UnresolvedLookupExpr":
        return n["name"]
    xs = n.get("inner", [])
    if n["kind"] == "CXXDependentScopeMemberExpr":
        receiver, = xs
        return expression(receiver) + "." + n["member"]
    if n["kind"] in ("CallExpr", "CXXOperatorCallExpr"):
        return tuple(map(expression, xs))
    if n["kind"] == "UnaryOperator":
        return (n["opcode"], expression(xs[0]))
    raise ValueError(n["kind"])


def failure(stmt):
    checked(stmt["kind"] == "IfStmt", "transfer guard")
    condition, reject = stmt["inner"]
    returned(reject, False)
    return expression(condition)


def extract_transfer():
    template = editor_declaration("undohistory.h", "EditHistory::transfer", "FunctionTemplateDecl", "transfer")
    body, = [n for n in template["inner"] if n["kind"] == "FunctionDecl" and not any(c["kind"] == "TemplateArgument" for c in n["inner"])]
    *args, statements = body["inner"]
    checked([a["name"] for a in args] == ["from", "to", "prepare"], "history arguments")
    step, read, init, prepare, pop, push, ok = statements["inner"]
    checked(failure(step) == ("!", ("historyStep", ("from.isEmpty",),
            ("operator==", ("operator&", "from"), ("operator&", "to")))), "transfer precondition")
    target, = read["inner"]
    inverse, = init["inner"]
    checked(target["name"] == "target" and expression(target["inner"][0]) == ("from.constLast",),
            "history endpoint")
    checked(inverse["name"] == "inverse" and inverse["inner"][0]["kind"] == "InitListExpr"
            and not inverse["inner"][0].get("inner"), "inverse initialization")
    checked(failure(prepare) == ("!", ("prepare", "target", "inverse")), "prepare before transfer")
    checked(expression(pop) == ("from.removeLast",) and
            expression(push) == ("to.append", ("move", "inverse")), "linear transfer")
    returned(ok, True)
    return """From Corelib Require Import Lists.ListDef.
Require Import Kernel EditRender.
Definition nativeTransfer {Endpoint State:Type} (alias:bool) (src dst:list Endpoint)
           (prepare:Endpoint -> option (State * Endpoint)) :=
  if historyStep (match src with [] => true | _ => false end) alias then
    match src with
    | [] => None
    | target::rest =>
      match prepare target with
      | None => None
      | Some (live,inverse) => Some (live,rest,inverse::dst)
      end
    end
  else None.
"""
