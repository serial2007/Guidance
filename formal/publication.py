"""Import the two normal publication paths and the final live-state write.

The projection treats preparation/materialisation as fallible and follows
the actual guards before and *after* assembly. An application-visible
effect here is the swap of the complete document state.
"""
if __package__:
    from .native import declaration, checked
    from .viewport import expr, lower, unique
else:
    from native import declaration, checked
    from viewport import expr, lower, unique


def extract_publication(record=None):
    if record is None:
        record = declaration("SourceEdit::Edit", complete=True)
    checked(record["name"] == "Edit", "source edit class")

    def method(name):
        f = unique(x for x in record["inner"] if x.get("name") == name)
        if f["kind"] == "FunctionTemplateDecl":
            f = unique(x for x in f["inner"] if x["kind"] == "CXXMethodDecl")
        return unique(x for x in f["inner"] if x["kind"] == "CompoundStmt")["inner"]

    def result(stmt):
        checked(stmt["kind"] == "ReturnStmt", "publication exit")
        return expr(stmt["inner"][0])

    def initial(stmt):
        decl, = stmt["inner"]
        value, = decl["inner"]
        return expr(value)

    # Keep the pair (owner, revision) distinct. A counter wrap must
    # allocate a fresh owner, so the old weak ticket is never live again.
    *assertion, rollover, install = method("install")
    checked(len(assertion) <= 1 and expr(install) == ("swap","document.state","next"),
            "atomic root swap")
    limit, replace, bump = map(expr, rollover["inner"])
    revision = (("operator->","document.lifetime"),"revision")
    checked(limit == ("==",revision,("max",)) and
            replace == ("operator=","document.lifetime",("make_shared",)) and
            bump == ("++",revision), "revision rollover")

    acquire, ret = method("current")
    checked(initial(acquire)==("this.lifetime.lock",), "live ticket")
    gate = result(ret)
    ready = ("publishable","this.valid","ready","this.revision",
             (("operator->","live"),"revision"))
    current = lower(gate, {("live.operator bool",):"alive",
                           ready:"(publishable valid ready issued revision)"})

    snapshot, guard, call, ok = method("publish")
    checked(initial(snapshot) == ("fields",("move","output.text"),("ownedText",("move","rich")),
                                  ("move","this.spelling"),"this.endingBasis"), "complete snapshot")
    check, failed = guard["inner"]
    reject = lower(expr(check), {("this.current",True):"(nativeCurrent alive valid true issued revision)"})
    checked(result(failed) is False and result(ok) is True and
            expr(call) == ("install","this.target",("move","next")), "checked publish")

    validate, prepare, branch, done = method("commit")
    checked(expr(validate)==("=","this.valid",("this.current","this.staged")), "staging")
    self_move = ("move",("*","this"))
    checked(initial(prepare)==((self_move,"assemble"),), "assembly")
    unavailable, failure = branch["inner"]
    no_output = lower(expr(unavailable), {("result.operator bool",):"assembled"})
    checked(result(failure) is False and result(done) == ((self_move,"publish"),
            ("construct","Completed",("move",("operator*","result"))), ("move","rich")), "commit")
    checked(result(method("publishGaps")[-1]) == ((("move","edit"),"publish"),
            ("construct","Completed",((("move","writer"),"finish"),)),("move","rich")),
            "final writer must also use publication gate")
    return f"""
Definition nativeCurrent (alive valid ready:bool) (issued revision:nat) := {current}.
Definition nativePublish (alive valid:bool) (issued revision:nat) :=
  if {reject} then false else true.
Definition nativeConfirm (liveBefore liveAfter valid staged assembled:bool)
                          (issued revBefore revAfter:nat) :=
  let approved := nativeCurrent liveBefore valid staged issued revBefore in
  if {no_output} then false else nativePublish liveAfter approved issued revAfter.
"""
