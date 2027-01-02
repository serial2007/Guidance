"""Translate the role/size decisions and their concrete Qt arguments.

Family and property reads are values, not observations of the font Qt
eventually selected. Layout consumes the final, possibly fitted family.
"""
if __package__:
    from .frames import methods, init, expect, returned, early, expr, strip, checked, unique
    from .viewport import editor_declaration
else:
    from frames import methods, init, expect, returned, early, expr, strip, checked, unique
    from viewport import editor_declaration


def function(header, ns, name):
    return editor_declaration("../document/" + header, ns + "::" + name,
                              "FunctionDecl", name, definition=True)["inner"][-1]["inner"]


def singleton(node):
    n = strip(node)
    checked(n["kind"] in ("CXXTemporaryObjectExpr", "CXXConstructExpr") and
            n["type"]["qualType"] in ("QStringList", "const QStringList"), "one requested queue")
    value = unique(n["inner"])
    checked(value["kind"] == "CXXStdInitializerListExpr", "QStringList initializer")
    expect(unique(value["inner"]), ("fields", "chosen"))


def resolution(m):
    returned(unique(m["face"]), ("face", ("f.isImageFormat",), ("isFormula", "f"),
                                 "verbatim", ("f.fontFixedPitch",)))
    source, size, value = m["points"]
    expect(init(source, "f"), ("this.read",))
    expect(init(size, "size"), ("authoredPointSize", "f"))
    returned(value, ("if", ("inherited", ("f.boolProperty", "AutoSize"),
                 ("&&", (">", "size", "0"), ("isfinite", "size"))), "fallback", "size"))
    auto, equation, fitted, plain = m["authoredPointSize"]
    checked(early(auto, "0") == ("f.boolProperty", "AutoSize"), "inherited size")
    checked(early(equation, ("f.doubleProperty", "FontSize")) == ("isFormula", "f"), "formula size")
    checked(early(fitted, ("f.doubleProperty", "BasePointSize")) ==
            ("&&", ("&&", ("f.fontFixedPitch",), ("!", ("f.isImageFormat",))),
             ("f.hasProperty", "BasePointSize")), "logical grid size")
    returned(plain, ("basePointSize", "f"))
    name, select = m["family"]
    expect(init(name, "name"), ("format.stringProperty", "Family"))
    returned(select, ("if", ("name.isEmpty",), "fallback", "name"))
    chosen, families, pitch, result = m["codeFormat"]
    expect(init(chosen, "chosen"), ("family", "f", "family"))
    guard, store = families["inner"]
    op, current, wanted = strip(guard)["inner"]
    expect(op, "operator!=")
    expect(current, ((("f.fontFamilies",), "toStringList"),))
    singleton(wanted)
    set_queue, supplied = strip(store)["inner"]
    expect(set_queue, "f.setFontFamilies")
    singleton(supplied)
    checked(list(map(expr, pitch["inner"])) == [("!", ("f.fontFixedPitch",)),
            ("f.setFontFixedPitch", True)], "fixed-pitch display")
    returned(result, "f")
    returned(unique(m["measurement"]), ("if", ("directMetrics", ("f.isImageFormat",),
            ("f.fontFixedPitch",)), ((("f.fontFamilies",), "toStringList"),), ("this.metricFamilies", "f")))


def guard(n):
    test, skip = n["inner"]
    expect(test, ("!=", ("face", "cf", "blockCode"), "Code"))
    checked(skip["kind"] == "ContinueStmt", "object and prose bypass the fixed grid")


def installed(m):
    apply = m["applyCodeFont"]
    expect(init(apply[0], "family"), ("codeFontFamily",))
    loop = unique(x for x in apply if x["kind"] == "ForStmt")
    code, _, runs, marker = loop["inner"][-1]["inner"]
    expect(init(code, "blockCode"), ("verbatim", "b"))
    frag, cf, skip, _, output, append = runs["inner"][-1]["inner"]
    expect(init(frag, "frag"), ("it.fragment",))
    expect(init(cf, "cf"), ("frag.charFormat",))
    guard(skip)
    expect(init(output, "nf"), ("codeFormat", "cf", "family"))
    expect(append["inner"][0], ("operator!=", "nf", "cf"))
    expect(append["inner"][1], ("changes.append", ("fields", ("frag.position",),
               ("+", ("frag.position",), ("frag.length",)), "nf")))
    expect(marker["inner"][0], "blockCode")
    expect(init(marker["inner"][1]["inner"][2], "marker"), ("codeFormat", "bcf", "family"))
    local = m["applyMonoMetrics"]
    expect(init(local[6], "codeFamily"), ("codeFontFamily",))
    base = init(local[10], "monoBaseFormat")["inner"][-1]["inner"]
    expect(base[6], ("operator=", "out", ("codeFormat", "out", "codeFamily")))
    expect(base[-2], ("setDisplayPointSize", "out", ("*", "base", "zoom"), "zoom", "inherited"))
    returned(base[-1], "out")
    s = local[15]["inner"][-1]["inner"][-1]["inner"][-1]["inner"]
    guard(s[2])
    expect(s[5]["inner"][0], "restoreGrid")
    expect(s[5]["inner"][1]["inner"][0], ("operator=", "cf", ("operator()", "monoBaseFormat", "bcf", "blockBase")))
    expect(unique(s[5]["inner"][2]["inner"]), ("operator=", "cf", ("codeFormat", "cf", "codeFamily")))
    expect(init(s[9], "resolved"), ("&&", ("!", "syncHinting"), ("operator==", "cf", ("frag.charFormat",))))
    expect(s[10]["inner"][0], ("reuseAscii", "resolved", "hadMeta", ("styled", "cf"), ("plainAscii", "text")))
    checked(s[10]["inner"][1]["kind"] == "ContinueStmt", "only reuse a resolved grid")
    expect(init(s[12], "display"), ("*", "base", "zoom"))
    expect(init(s[13], "metrics"), ("get", ("family", "cf", "codeFamily"), "display"))
    output, hint, fit, publish = s[-1]["inner"][-1]["inner"]
    expect(init(output, "nf"), ("if", "hadMeta", ("operator()", "monoBaseFormat", "cf", "base"), "cf"))
    expect(hint["inner"][0], "syncHinting")
    expect(fit["inner"][0], ("fitCells", "nf", "metrics", "run", "text"))
    expect(publish["inner"][0], ("operator!=", "nf", ("frag.charFormat",)))


def rows(m):
    first, last, span, local, expand, normalize, layout = m["finishPaste"]
    expect(init(first, "first"), ((("this.document",), "findBlock"),
           ("qBound", "0", "start", ("-", ((("this.document",), "characterCount"),), "1"))))
    expect(init(last, "last"), ((("this.textCursor",), "blockNumber"),))
    expect(init(span, "rows"), ("fields", ("qMin", ("first.blockNumber",), "last"),
           ("+", ("qMax", ("first.blockNumber",), "last"), "1")))
    expect(init(local, "local"), ("&&", ("this.dirtyFirst.isValid",), ("this.dirtyLast.isValid",)))
    expect(expand["inner"][0], "local")
    low, high = expand["inner"][1]["inner"]
    expect(low, ("=", "rows.first", ("construct", "int", ("earlier", "rows.first", ("this.dirtyFirst.blockNumber",)))))
    expect(high, ("=", "rows.end", ("construct", "int", ("later", "rows.end", ("+", ("this.dirtyLast.blockNumber",), "1")))))
    expect(normalize["inner"][0], ("this.afterPaste.operator bool",))
    expect(normalize["inner"][1], ("operator()", "this.afterPaste", "rows"))
    expect(layout["inner"][0], "local")
    expect(layout["inner"][1]["inner"][-1], ("this.finishLayout",))
    expect(unique(layout["inner"][2]["inner"]), ("this.reflowLayout",))
    measure, empty, zero, loop, output = m["textHeight"]
    returned(unique(init(measure, "measure")["inner"][-1]["inner"]),
             (("metrics.measure", ((("cf.font",), "resolve"), "base"), ("fonts.measurement", "cf")), "height"))
    checked(early(empty, ("operator()", "measure", ("b.charFormat",))) ==
            ((("b.begin",), "atEnd"),), "an empty row uses the marker")
    expect(init(zero, "height"), "0")
    frag, index, found, miss, reject, step = loop["inner"][-1]["inner"]
    expect(init(frag, "frag"), ("it.fragment",))
    expect(init(index, "index"), ("frag.charFormatIndex",))
    expect(init(found, "found"), ("heights.constFind", "index"))
    expect(miss["inner"][0], ("operator==", "found", ("heights.cend",)))
    cf, text, cache = miss["inner"][1]["inner"]
    expect(init(cf, "cf"), ("frag.charFormat",))
    expect(init(text, "text"), ("==", ((("textFormat", "cf"), "objectType"),), "NoObject"))
    expect(cache, ("operator=", "found", ("heights.insert", "index", ("if", "text",
           ("operator()", "measure", "cf"), ("-", "1")))))
    checked(early(reject, "0") == ("<", ("found.value",), "0"), "intrinsic object")
    expect(step, ("=", "height", ("qMax", "height", ("found.value",))))
    returned(output, "height")


def extract_typography(translate, header):
    m = methods("document/style.h", "Prose::Style", dict(face=2, points=1))
    m.update(methods("document/render.h", "Rendering::Render", dict(codeFormat=2)))
    m.update(methods("editor/formatting.h", "ScriptFonts", dict(measurement=1)))
    m["authoredPointSize"] = function("markdown.h", "Markdown", "authoredPointSize")
    m["family"] = function("markdown.h", "MonoMeta", "family")
    m.update(methods("editor/editor.h", "Editor", dict(applyCodeFont=2)))
    m.update(methods("editor/writingpage.h", "WritingPage", dict(applyMonoMetrics=4, textHeight=5, finishPaste=1)))
    resolution(m)
    installed(m)
    rows(m)
    return translate(header, "TypographyKernel") + PROGRAM


PROGRAM = """
From Corelib Require Import Lists.ListDef.
Require Import EditRender.
Require ScriptFaceProgram.
Definition authored automatic formula fixed image fitted (formulaSize baseSize logical:Text) :=
 if automatic:bool then [] else if formula:bool then formulaSize else
 if andb (andb fixed (negb image)) fitted then baseSize else logical.
Definition chosen (local fallback:Text) := match local with []=>fallback|_=>local end.
Definition queueEqual (a b:list Text):{a=b}+{a<>b}.
Proof. repeat decide equality. Defined.
Definition codeFormat (current:list Text) fixed local fallback :=
 let q:=[chosen local fallback] in
 (if queueEqual current q  then current else q,if fixed:bool then fixed else true).
Definition measurement fonts f :=
 let a:=ScriptFaceProgram.authored f in
 if directMetrics (ScriptFaceProgram.imageFormat a) (ScriptFaceProgram.fixedPitch a)
 then ScriptFaceProgram.valueOr [] (ScriptFaceProgram.familyProperty f)
 else ScriptFaceProgram.metricFamilies fonts f.
Definition pasteRange first last dirty :=
 let lo:=Nat.min first last in let hi:=S (Nat.max first last) in
 match dirty with Some (a,z)=>(earlier lo a,later hi (S z)) | None=>(lo,hi) end.
Fixpoint measuredHeight (hs:list (option nat)) h :=
 match hs with []=>h | None::_=>0 | Some n::rest=>measuredHeight rest (Nat.max h n) end.
Definition textHeight marker hs:=match hs with []=>marker|_=>measuredHeight hs 0 end.
"""
