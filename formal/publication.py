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


def rollover_program(record):
    install = unique(x for x in record["inner"] if x.get("name") == "install")
    statements = unique(x for x in install["inner"] if x["kind"] == "CompoundStmt")
    *assertion, rollover, swap = statements["inner"]
    checked(len(assertion) <= 1 and expr(swap) == ("swap","document.state","next"),
            "atomic root swap")
    limit, replace, bump = map(expr, rollover["inner"])
    revision = (("operator->","document.lifetime"),"revision")
    checked(limit == ("==",revision,("max",)) and
            replace == ("operator=","document.lifetime",("make_shared",)) and
            bump == ("++",revision), "revision rollover")
    # Generations label distinct shared ownership groups in their order
    # of allocation. They are proof data, not finite machine addresses.
    return """Definition nextTicket (limit owner revision:nat) :=
  if Nat.eqb revision limit then (S owner,0) else (owner,S revision).
"""


def extract_clock(record):
    doc = declaration("SourceEdit::Document", complete=True)
    lifetime = unique(x for x in doc["inner"] if x.get("name") == "Lifetime")
    counter = unique(x for x in lifetime["inner"] if x["kind"] == "FieldDecl")
    owner = unique(x for x in doc["inner"] if x.get("name") == "lifetime")
    checked(counter["name"] == "revision" and counter["type"]["qualType"] == "quint64"
            and expr(counter["inner"][0]) == "0" and owner["type"]["qualType"] == "std::shared_ptr<Lifetime>"
            and expr(owner["inner"][0]) == ("make_shared",), "document clock initialization")
    ctor = unique(x for x in record["inner"] if x["kind"] == "CXXConstructorDecl"
                  and x["type"]["qualType"] == "void (Document &)")
    bindings = {x["anyInit"]["name"]: expr(x["inner"][0]) for x in ctor["inner"]
                if x.get("anyInit", {}).get("name") in ("target", "lifetime", "revision")}
    handle = unique(x for x in record["inner"] if x.get("name") == "lifetime")
    checked(bindings == {"target":"document", "lifetime":"document.lifetime",
            "revision":(("operator->","document.lifetime"),"revision")} and
            handle["type"]["qualType"] == "const std::weak_ptr<const Document::Lifetime>",
            "ticket must not extend document lifetime")
    observation=unique(x for x in doc["inner"] if x.get("name")=="Observation")
    make=unique(x for x in observation["inner"] if x.get("kind")=="CXXConstructorDecl" and
                x["type"]["qualType"]=="void (const Document &)")
    capture={x["anyInit"]["name"]:expr(x["inner"][0]) for x in make["inner"] if "anyInit" in x}
    fields={x["name"]:x["type"]["qualType"] for x in observation["inner"] if x["kind"]=="FieldDecl"}
    checked(capture=={"owner":"doc.lifetime","revision":(("operator->","doc.lifetime"),"revision")} and
            fields=={"owner":"const std::weak_ptr<const Lifetime>","revision":"const quint64"},
            "read-only observation of the same source clock")
    current=unique(x for x in observation["inner"] if x.get("name")=="current")
    take,decide=current["inner"][-1]["inner"]
    checked(expr(take["inner"][0]["inner"][0])==("this.owner.lock",),"lifetime reacquired")
    gate=lower(expr(decide["inner"][0]),{
        ("live.operator bool",):"alive",
        ("publishable",True,True,"this.revision",(("operator->","live"),"revision")):
            "(Kernel.publishable true true issued now)"})
    return rollover_program(record)+f"""Require Kernel.
Definition observation (alive:bool) (issued now:nat):={gate}.
"""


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
    rollover_program(record)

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
    checked(result(method("publishGaps")[-1]) == ((("move","edit"),"commit"), ("move","rich")),
            "all assemblies must use the same commit")
    return f"""
Definition nativeCurrent (alive valid ready:bool) (issued revision:nat) := {current}.
Definition nativePublish (alive valid:bool) (issued revision:nat) :=
  if {reject} then false else true.
Definition nativeConfirm (liveBefore liveAfter valid staged assembled:bool)
                          (issued revBefore revAfter:nat) :=
  let approved := nativeCurrent liveBefore valid staged issued revBefore in
  if {no_output} then false else nativePublish liveAfter approved issued revAfter.
"""
