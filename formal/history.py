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

def extract_replay():
    """Distinguish source lifetime from the token used to rejoin a view.

    A serialized state may be a frozen section. Its own eligibility and
    materializer precede any attempt to use deferred input runs.
    """
    if __package__:
        from .frames import methods, early, expect, arrow
        from .viewport import expr, lower
    else:
        from frames import methods, early, expect, arrow
        from viewport import expr, lower
    m = methods("editor/undohistory.h","UndoHistory",{"retainBasis":1, "step":2})
    guard, _, attach = m["retainBasis"]
    acquire = lower(early(guard,None), {("this.inputBasis.operator bool",):"provider",
                                       ("state.input.epoch.expired",):"expired"})
    permit, set_base = attach["inner"]
    pick = lower(expr(permit), {("state.serialized.operator bool",):"sealed", "published":"published"})
    expect(set_base, ("operator=", "state.input.basis", ("operator()","this.inputBasis","published")))
    steps = m["step"]
    check, saved, pending = steps[14]["inner"]
    hooks = {("state.serialized.operator bool",):"sealed", ("this.restored.operator bool",):"restore",
             ("state.input.basis.operator bool",):"bound",
             ("operator!=",("state.input.epoch.lock",),"this.inputEpoch"):"detached",
             ("this.resolveInput.operator bool",):"resolver"}
    first = lower(expr(check),hooks)
    load, plain = saved["inner"][0]["inner"][2]["inner"]
    expect(load, ("operator=","version",("*","saved")))
    checked(list(map(expr,plain["inner"]))==[("state.input.basis.operator bool",),
            ("operator=","visible",(((arrow("state.input.basis","visible")),"copy"),))], "paired saved spelling")
    test, prepare = pending["inner"]
    resolve = lower(expr(test),hooks)
    expect(prepare["inner"][0], ("operator=","version",("operator()","this.resolveInput",
           ("operator*","state.input.basis"),"state.input.runs","visible")))
    transfer = steps[16]["inner"][0]["inner"][0]
    call, source, destination, fn = transfer["inner"]
    checked(call["name"]=="transfer" and expr(source)=="from" and expr(destination)=="to", "transfer order")
    save, keep, _ = fn["inner"][-1]["inner"][-3:]
    expect(save, ("operator=","inverse.serialized","this.serialized"))
    expect(keep, ("this.retainBasis","inverse"))
    expect(steps[22], ("operator=","this.serialized","state.serialized"))
    checked(list(map(expr,steps[23]["inner"]))==[
        ("&&",("!",("this.serialized.operator bool",)),("version.operator bool",)),
        ("operator=","this.serialized",("operator*","version"))], "preserve the resolved inverse")
    branch = steps[-3]["inner"]
    expect(branch[0],"rejoin")
    expect(branch[2]["inner"][1],("operator()","this.restored",("operator*","version"),"geometryBase","visible"))
    return f"""Definition retainInput (provider expired sealed published:bool) :=
  if {acquire} then false else {pick}.
Definition resolvePrior (sealed restore bound detached resolver:bool) :=
  if {first} then false else {resolve}.
"""
