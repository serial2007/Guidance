"""Lower the release-build script font decision and the two nested scans.

Resolve qualified callees, fields, parameter types and aggregate layouts
in libclang. Inspect the release assertion in Clang JSON for insertProse.
Qt properties are modelled by presence plus their observable value. The
callback trace records visits, not arbitrary side effects of external visitors.
"""
import shlex
import subprocess

if __package__:
    from .native import CLANG, checked
    from .frames import methods, expr, strip, init, early
    from .scope import ROOT, cx, functions, identifier
    from .viewport import lower
else:
    from native import CLANG, checked
    from frames import methods, expr, strip, init, early
    from scope import ROOT, cx, functions, identifier
    from viewport import lower


def expect(got, want):
    checked(got == want, (got, want))


def tree(n):
    """Small, rejecting AST. Keep each receiver, argument and control edge."""
    k = n.kind.name
    children = [c for c in n.get_children()
                if c.kind.name not in {"TYPE_REF", "TEMPLATE_REF", "NAMESPACE_REF"}]
    if k == "UNEXPOSED_EXPR" and not children:
        checked(n.type.spelling in ("const QVariant", "Qt::CaseSensitivity", "QTextCursor::MoveMode"), n.type.spelling)
        return ("default", n.type.spelling)
    if k in ("UNEXPOSED_EXPR", "PAREN_EXPR"):
        child, = children
        return tree(child)
    if k in ("BINARY_OPERATOR", "COMPOUND_ASSIGNMENT_OPERATOR"):
        op = {"LAnd": "&&", "LOr": "||", "LE": "<=", "LT": "<", "GE": ">=",
              "GT": ">", "EQ": "==", "Add": "+", "Sub": "-", "Assign": "=",
              "AddAssign": "+="}[n.binary_operator.name]
        return (op, *map(tree, children))
    if k == "UNARY_OPERATOR":
        return (next(n.get_tokens()).spelling, *map(tree, children))
    if k in ("CXX_BOOL_LITERAL_EXPR", "INTEGER_LITERAL"):
        literal, = n.get_tokens()
        return literal.spelling
    if k == "STRING_LITERAL":
        return n.spelling
    if k == "MEMBER_REF":
        return identifier(n.referenced)
    if k == "CXX_THIS_EXPR":
        return "this"
    if k == "DECL_REF_EXPR":
        ref = n.referenced
        if ref and ref.kind.name in ("VAR_DECL", "PARM_DECL") and ref.semantic_parent.kind.name != "NAMESPACE":
            return n.spelling
        return identifier(ref) if ref else n.spelling
    if k == "MEMBER_REF_EXPR":
        name = identifier(n.referenced)
        return (name, *map(tree, children)) if children else name
    if k == "CALL_EXPR":
        name = identifier(n.referenced) if n.referenced else None
        args = tuple(map(tree, children))
        if n.referenced and n.referenced.kind.name == "CONSTRUCTOR":
            return (name, *args)
        if name is None and args[0] == "std::numeric_limits::max":
            expect((len(args), n.type.spelling), (1, "int"))
            return ("intMax",)
        if name is None and args[0] == "scriptRuns":
            return args
        if name in ("QTextFormat::operator!=", "QList::operator<<", "QList::operator=") or name is None:
            lhs, op, rhs = args
            expect(op, name or "operator!=")
            return (op, lhs, rhs)
        fn, *parameters = args
        if n.referenced.kind.name in ("VAR_DECL", "PARM_DECL"):
            expect(fn, n.referenced.spelling)
            return (fn, *parameters)
        if isinstance(fn, tuple):
            expect(fn[0], name)
            return (*fn, *parameters)
        expect(fn, name)
        return (fn, *parameters)
    if k == "CXX_FUNCTIONAL_CAST_EXPR":
        child, = children
        if n.type.spelling == "int":
            return ("int", tree(child))
        checked(n.type.spelling in ("Prose::Style", "QFontInfo"), n.type.spelling)
        return tree(child)
    if k == "DECL_STMT":
        decl, = children
        expect(decl.kind.name, "VAR_DECL")
        return tree(decl)
    if k == "LAMBDA_EXPR":
        # A mutable copy of runs would leave the caller unchanged.
        tokens = n.get_tokens()
        expect(tuple(next(tokens).spelling for _ in range(4)), ("[", "&", "]", "("))
    if k == "CXX_FOR_RANGE_STMT":
        var, collection, body = children
        expect(var.kind.name, "VAR_DECL")
        dereference, = var.get_children()
        expect(identifier(dereference.referenced), "QList::const_iterator::operator*")
        return ("each", var.spelling, tree(collection), tree(body))
    if k == "INIT_LIST_EXPR" and n.type.spelling in ("Markdown::FormatChange", "ScriptFonts"):
        layout = [(f.spelling, f.type.spelling) for f in n.type.get_fields()]
        expect(layout, {"Markdown::FormatChange": [("from", "int"), ("to", "int"), ("format", "QTextCharFormat")],
                        "ScriptFonts": [("primary", "QStringList"), ("english", "QString")]}[n.type.spelling])
    if k == "VAR_DECL":
        return ("let", n.spelling, n.type.spelling, *map(tree, children))
    if k == "PARM_DECL":
        return (n.spelling, n.type.spelling)
    tag = {"COMPOUND_STMT": "block", "RETURN_STMT": "return", "IF_STMT": "if",
           "CONDITIONAL_OPERATOR": "select", "LAMBDA_EXPR": "lambda", "INIT_LIST_EXPR": "fields",
           "WHILE_STMT": "while", "BREAK_STMT": "break", "FOR_STMT": "for"}[k]
    return (tag, *map(tree, children))


def read_sources():
    flags = shlex.split(subprocess.check_output([
        "pkg-config", "--cflags", "Qt6Widgets", "Qt6Network", "Qt6PrintSupport",
        "Qt6Svg", "Qt6Concurrent", "Qt6DBus"], text=True))
    resource = subprocess.check_output(["clang++", "-print-resource-dir"], text=True).strip()
    unit = cx.Index.create().parse(str(ROOT / "src/editor/formatting.h"), args=[
        *CLANG[1:], "-x", "c++", "-I", str(ROOT / "src"), "-I", str(ROOT / "third_party/qmarkdowntextedit"),
        "-resource-dir=" + resource, "-Wno-pragma-once-outside-header", *flags])
    for error in unit.diagnostics:
        checked(error.severity < cx.Diagnostic.Error, str(error))
    # In particular apply and appendTextFormats must write through
    # references. Passing either output by value has different semantics.
    wanted = {
        "FontMeta::hasQueue": ("f", "bool (const QTextCharFormat &)"),
        "FontMeta::usesFallback": ("f", "bool (const QTextCharFormat &)"),
        "Prose::Style::resolve": ("specified local fallback", "T (bool, const T &, const T &)"),
        "SourceAccess::ReadOnly::ReadOnly<Value>": ("source", "void (const Value &)"),
        "SourceAccess::ReadOnly::read": ("", "const Value &() const &"),
        "Prose::Style::Style": ("source", "void (const QTextCharFormat &)"),
        "Prose::Style::english": ("fallback", "QString (const QString &) const"),
        "ScriptFonts::defaults": ("fallback", "ScriptFonts (const QFont &)"),
        "ScriptFonts::metricFamilies": ("f", "QStringList (const QTextCharFormat &) const"),
        "Markdown::textFormat": ("f", "QTextCharFormat (QTextCharFormat)"),
        "Markdown::supportsScriptFont": ("f", "bool (const QTextCharFormat &)"),
        "Markdown::setFormats": ("edit changes", "void (QTextCursor &, const QList<FormatChange> &)"),
        "Markdown::applyFormats": ("edit changes markers",
            "void (QTextCursor, const QList<FormatChange> &, const QList<QPair<int, QTextCharFormat>> &)"),
        "ScriptFonts::usesEnglish": ("western hasOverride", "bool (bool, bool)"),
        "ScriptFonts::families": ("western", "QStringList (bool) const"),
        "ScriptFonts::forFormat": ("f", "ScriptFonts (const QTextCharFormat &) const"),
        "ScriptFonts::apply": ("f western", "void (QTextCharFormat &, bool) const"),
        "Formatting::isEastAsianCodePoint": ("cp", "bool (uint)"),
        "Formatting::isWesternCodePoint": ("cp", "bool (uint)"),
        "Formatting::resolveInput": ("text style defaults emitRun",
            "void (const QString &, const QTextCharFormat &, const ScriptFonts &, Emit)"),
        "Formatting::scriptRuns": ("text start end visit", "void (const QString &, int, int, Visit)"),
        "Formatting::appendTextFormats": ("runs defaults frag from to f",
            "void (QList<Markdown::FormatChange> &, const ScriptFonts &, const QTextFragment &, int, int, const QTextCharFormat &)")}
    found = {}
    for function in functions(unit.cursor):
        name = identifier(function)
        if name not in wanted:
            continue
        checked(name not in found, name)
        nodes = list(function.get_children())
        params = tuple(c.spelling for c in nodes if c.kind.name == "PARM_DECL")
        expect((" ".join(params), function.type.spelling), wanted[name])
        body, = (c for c in nodes if c.kind.name == "COMPOUND_STMT")
        if function.kind.name == "CONSTRUCTOR":
            prefix = tuple(tree(c) for c in nodes if c.kind.name not in {"TYPE_REF", "PARM_DECL", "COMPOUND_STMT"})
            found[name] = prefix + (tree(body),)
        else:
            found[name] = tree(body)[1:]
    expect(found.keys(), wanted.keys())
    return found


def returned(body):
    ((tag, value),) = body
    expect(tag, "return")
    return value


def style_program(m):
    queue = lower(returned(m["FontMeta::hasQueue"]), {
        ("QTextFormat::hasProperty", "f", "FontMeta::Queue"): "(present (localQueue (authored f)))",
        ("QTextFormat::hasProperty", "f", "FontMeta::English"): "(present (localEnglish (authored f)))"})
    fallback = lower(returned(m["FontMeta::usesFallback"]), {
        ("QTextFormat::boolProperty", "f", "FontMeta::AutoFamily"): "(valueOr false (automaticFamily f))",
        ("QTextFormat::hasProperty", "f", "QTextFormat::Property::FontFamilies"): "(present (familyProperty f))"})
    expect(returned(m["Prose::Style::resolve"]), ("select", "specified", "local", "fallback"))
    expect(m["SourceAccess::ReadOnly::ReadOnly<Value>"],
           ("SourceAccess::ReadOnly::snapshot", "source", ("block",)))
    expect(m["Prose::Style::Style"], (("SourceAccess::ReadOnly::ReadOnly", "source"), ("block",)))
    expect(returned(m["SourceAccess::ReadOnly::read"]), "SourceAccess::ReadOnly::snapshot")
    read = ("SourceAccess::ReadOnly::read",)
    expect(returned(m["Prose::Style::english"]), ("Prose::Style::resolve",
        ("QTextFormat::hasProperty", read, "FontMeta::English"),
        ("QTextFormat::stringProperty", read, "FontMeta::English"), "fallback"))
    use = lower(returned(m["ScriptFonts::usesEnglish"]), {"western": "western", "hasOverride": "hasOverride"})
    choose, test, yes, no = returned(m["ScriptFonts::families"])
    expect((choose, yes, no), ("select", ("QList::QList", ("fields", "ScriptFonts::english")),
                                ("QList::QList", "ScriptFonts::primary")))
    call, side, available = test
    expect((call, side), ("ScriptFonts::usesEnglish", "western"))
    override = lower(available, {("QString::isEmpty", "ScriptFonts::english"): "(vacant (englishName d))"})
    leave, local, answer = m["ScriptFonts::forFormat"]
    guards = {("FontMeta::hasQueue", "f"): "(hasQueue f)", ("FontMeta::usesFallback", "f"): "(usesFallback f)"}
    tag, skip, direct = leave
    expect((tag, direct), ("if", ("return", ("ScriptFonts::ScriptFonts", ("*", "this")))))
    expect(local, ("let", "local", "const QStringList",
                   ("QVariant::toStringList", ("QTextFormat::property", "f", "FontMeta::Queue"))))
    tag, selected, english = returned((answer,))
    expect((tag, english), ("fields", ("Prose::Style::english", ("Prose::Style::Style", "f"), "ScriptFonts::english")))
    tag, empty, primary, replacement = selected
    expect((tag, primary, replacement), ("select", "ScriptFonts::primary", "local"))
    local_empty = lower(empty, {("QList::isEmpty", "local"): "(vacant local)"})

    leave, names, physical, auto = m["ScriptFonts::apply"]
    tag, stop, ret = leave
    expect((tag, ret), ("if", ("return",)))
    expect(names, ("let", "names", "const QStringList", ("ScriptFonts::families", "western")))
    tag, empty, clear, set_names = physical
    expect((tag, clear, set_names), ("if",
        ("QTextFormat::clearProperty", "f", "QTextFormat::Property::FontFamilies"),
        ("QTextCharFormat::setFontFamilies", "f", "names")))
    no_names = lower(empty, {("QList::isEmpty", "names"): "(vacant names)"})
    tag, explicit, clear, set_auto = auto
    expect((tag, clear, set_auto), ("if", ("QTextFormat::clearProperty", "f", "FontMeta::AutoFamily"),
        ("QTextFormat::setProperty", "f", "FontMeta::AutoFamily", ("QVariant::QVariant", "true"))))

    # Only objectType is read from the temporary copy returned by textFormat.
    (tag, obj, actions), ret = m["Markdown::textFormat"]
    expect((tag, ret), ("if", ("return", ("QTextCharFormat::QTextCharFormat", "f"))))
    expect(actions, ("block",
        ("QTextFormat::clearProperty", "f", "QTextFormat::Property::ObjectType"),
        ("QTextFormat::clearProperty", "f", "QTextFormat::Property::ObjectIndex"),
        ("QTextFormat::clearProperty", "f", "QTextFormat::Property::BackgroundBrush"),
        ("for", ("let", "key", "int", "QTextFormat::Property::TableCellRowSpan"),
         ("<=", "key", "QTextFormat::Property::TableCellRightBorderBrush"), ("++", "key"),
         ("QTextFormat::clearProperty", "f", "key"))))
    kind = ("QTextFormat::objectType", "f")
    table = lower(obj, {
        ("==", kind, "QTextFormat::ObjectTypes::TableCellObject"): "(isCell obj)",
        ("==", kind, "QTextFormat::ObjectTypes::TableObject"): "(isTable obj)"})
    supports = lower(returned(m["Markdown::supportsScriptFont"]), {
        ("QTextFormat::isImageFormat", "f"): "(imageFormat (authored f))",
        ("QTextCharFormat::fontFixedPitch", "f"): "(fixedPitch (authored f))",
        ("==", ("QTextFormat::objectType", ("Markdown::textFormat", ("QTextCharFormat::QTextCharFormat", "f"))),
         "QTextFormat::ObjectTypes::NoObject"): "(isPlain (textObject (objectKind (authored f))))"})
    return f"""From Corelib Require Import Lists.ListDef.
Require Import EditRender Native StringEditor.
Definition Queue := list Text.
Record ScriptFonts := fonts {{ primaryNames:Queue; englishName:Text }}.
Inductive ObjectKind := NoObject | TableCellObject | TableObject | OtherObject.
Record StyleSource := styleSource {{
  localQueue:option Queue; localEnglish:option Text; objectKind:ObjectKind;
  imageFormat:bool; fixedPitch:bool; otherProperties:Text
}}.
Record CharFormat := charFormat {{
  authored:StyleSource; familyProperty:option Queue; automaticFamily:option bool
}}.
Definition formatEqual (x y:CharFormat) : {{x=y}}+{{x<>y}}.
Proof. repeat decide equality. Defined.
Definition present {{A:Type}} (v:option A) := match v with Some _=>true | None=>false end.
Definition valueOr {{A:Type}} (d:A) (v:option A) := match v with Some x=>x | None=>d end.
Definition vacant {{A:Type}} (xs:list A) := match xs with []=>true | _=>false end.
Definition hasQueue f := {queue}.
Definition usesFallback f := {fallback}.
Definition styleEnglish (s:StyleSource) (fallback:Text) :=
  if present (localEnglish s) then valueOr [] (localEnglish s) else fallback.
Definition usesEnglish (western hasOverride:bool) := {use}.
Definition families d western :=
  if usesEnglish western {override} then [englishName d] else primaryNames d.
Definition forFormat d f :=
  if {lower(skip, guards)} then d else
  let local:=valueOr [] (localQueue (authored f)) in
  fonts (if {local_empty} then primaryNames d else local) (styleEnglish (authored f) (englishName d)).
Definition applyFace d f western :=
  if {lower(stop, guards)} then f else
  let names:=families d western in
  let f:=charFormat (authored f) (if {no_names} then None else Some names) (automaticFamily f) in
  charFormat (authored f) (familyProperty f) (if {lower(explicit, guards)} then None else Some true).
Definition isCell obj := match obj with TableCellObject=>true | _=>false end.
Definition isTable obj := match obj with TableObject=>true | _=>false end.
Definition isPlain obj := match obj with NoObject=>true | _=>false end.
Definition textObject obj := if {table} then NoObject else obj.
Definition supportsScript f := {supports}.
"""


def intervals(node):
    op, lhs, rhs = node
    if op == "||":
        return intervals(lhs) + intervals(rhs)
    lo, hi = lhs[2], rhs[2]
    expect(node, ("&&", (">=", "cp", lo), ("<=", "cp", hi)))
    return [(int(lo, 0), int(hi, 0))]


def scan_program(m):
    ranges = intervals(returned(m["Formatting::isEastAsianCodePoint"]))
    policy = "::".join(f"({lo},{hi})" for lo, hi in ranges)
    western = lower(returned(m["Formatting::isWesternCodePoint"]), {
        ("Formatting::isEastAsianCodePoint", "cp"): "(inRanges cp eastAsian)"})
    guard, classifier, loop = m["Formatting::scriptRuns"]
    # Signed comparisons are sequenced. Once start >= 0, a negative end
    # takes the second exit. Only nonnegative offsets reach the slice.
    expect(guard, ("if", ("||", ("||", ("<", "start", "0"), (">=", "start", "end")),
                   (">", "end", ("QString::size", "text"))), ("return",)))
    reject = lower(guard[1], {("<", "start", "0"): "false",
        (">=", "start", "end"): "(Nat.leb z a)", (">", "end", ("QString::size", "text")): "(Nat.ltb (length xs) z)"})
    tag, name, ty, fn = classifier
    expect((tag, name, ty, fn[:-1]), ("let", "classify", "auto", ("lambda", ("at", "int"), ("width", "int *"))))
    block, cp, width, pair, output, ret = fn[-1]
    here = ("QString::at", "text", "at")
    following = ("QString::at", "text", ("+", "at", "1"))
    expect((block, cp), ("block", ("let", "cp", "uint", ("QChar::unicode", here))))
    tag, paired, action = pair
    expect((tag, action[:2]), ("if", ("block", ("=", "cp", ("QChar::surrogateToUcs4", here, following)))))
    # at+1 is formed only inside a nonempty suffix. No lookahead read may
    # precede the strict bound. The two suffix cases specialize that bound.
    first = ("QChar::isHighSurrogate", here)
    another = ("<", ("+", "at", "1"), "end")
    second = ("QChar::isLowSurrogate", following)
    expect(paired, ("&&", ("&&", first, another), second))
    condition = lower(paired, {first: "(high x)", another: "more", second: "(low y)"})
    expect(width[:3], ("let", "count", "int"))
    expect(action[2][:2], ("=", "count"))
    step, double = int(width[3]), int(action[2][2])
    expect((width, action[2:]), (("let", "count", "int", "1"), (("=", "count", "2"),)))
    expect(output, ("if", "width", ("=", ("*", "width"), "count")))
    expect(ret, ("return", ("Formatting::isWesternCodePoint", "cp")))
    # Fuse the inner break and the next outer classify at the same offset:
    # the repeated pure read returns the same class on the immutable slice.
    tag, test, body = loop
    expect((tag, test, body[:4]), ("while", ("<", "start", "end"), ("block",
        ("let", "width", "int", "1"), ("let", "western", "const bool", ("classify", "start", ("&", "width"))),
        ("let", "next", "int", ("+", "start", "width")))))
    inner, visit, advance = body[4:]
    expect(inner, ("while", ("<", "next", "end"), ("block",
        ("let", "nextWidth", "int", "1"),
        ("if", ("operator!=", ("classify", "next", ("&", "nextWidth")), "western"), ("break",)),
        ("+=", "next", "nextWidth"))))
    expect((visit, advance), (("visit", "start", "next", "western"), ("=", "start", "next")))
    return f"""
Local Set Warnings "-abstract-large-number".
Definition eastAsian : list (nat*nat) := {policy}::nil.
Fixpoint inRanges (cp:nat) (rs:list (nat*nat)) : bool :=
  match rs with
  | []=>false
  | (lo,hi)::rest=>orb (andb (Nat.leb lo cp) (Nat.leb cp hi)) (inRanges cp rest)
  end.
Definition westernPoint cp := {western}.
Definition surrogateValue x y := 65536 + (x-55296)*1024 + (y-56320).
Definition paired x (more:bool) y := {condition}.
Record Visit := visit {{ beginAt:nat; stopAt:nat; west:bool }}.
Definition Pending := option (nat*bool).
Definition continueRun (p:nat) (active:Pending) (side:bool)
    (next:Pending->list Visit) :=
  match active with
  | None=>next (Some (p,side))
  | Some (start,western)=>
    if (if side then western else negb western) then next active
    else visit start p western :: next (Some (p,side))
  end.
Fixpoint scanRuns (xs:Text) (p:nat) (active:Pending) : list Visit :=
  match xs with
  | []=>match active with None=>[] | Some (start,b)=>[visit start p b] end
  | x::rest=>
    let single:=fun a=>scanRuns rest (p+{step}) a in
    match rest with
    | []=>continueRun p active (westernPoint x) single
    | y::tail=>if paired x true y
      then continueRun p active (westernPoint (surrogateValue x y))
             (fun a=>scanRuns tail (p+{double}) a)
      else continueRun p active (westernPoint x) single
    end
  end.
Definition scriptRuns (xs:Text) (start stop:Argument) : list Visit :=
  match start,stop with
  | Offset a,Offset z=>
      if {reject} then []
      else scanRuns (selected xs a (z-a)) a None
  | _,_=>[]
  end.
"""


def append_program(m):
    valid, base, guard, old, plain, resolve, scan = m["Formatting::appendTextFormats"]
    expect(valid, ("if", ("!", ("QTextFragment::isValid", "frag")), ("return",)))
    expect(base, ("let", "base", "const int", ("QTextFragment::position", "frag")))
    # This order makes both signed subtractions nonnegative before use.
    expect(guard, ("if", ("||", ("||", ("||", ("<", "base", "0"), ("<", "from", "base")),
                       (">=", "from", "to")), (">", ("-", "to", "base"), ("QTextFragment::length", "frag"))),
                   ("return",)))
    reject = lower(guard[1], {("<", "base", "0"): "false", ("<", "from", "base"): "(Nat.ltb a b)",
        (">=", "from", "to"): "(Nat.leb z a)",
        (">", ("-", "to", "base"), ("QTextFragment::length", "frag")): "(Nat.ltb n (z-b))"})
    expect(old, ("let", "before", "const QTextCharFormat", ("QTextFragment::charFormat", "frag")))
    tag, test, fast = plain
    expect((tag, fast), ("if", ("block",
        ("if", ("QTextFormat::operator!=", "f", "before"),
         ("QList::append", "runs", ("fields", "from", "to", "f"))), ("return",))))
    plain_test = lower(test, {
        ("Markdown::supportsScriptFont", "f"): "(supportsScript f)",
        ("FontMeta::hasQueue", "f"): "(hasQueue f)", ("FontMeta::usesFallback", "f"): "(usesFallback f)"})
    expect(resolve, ("let", "fonts", "const ScriptFonts", ("ScriptFonts::forFormat", "defaults", "f")))
    expect(scan[:-1], ("Formatting::scriptRuns", ("QTextFragment::text", "frag"),
                       ("-", "from", "base"), ("-", "to", "base")))
    expect(scan[-1], ("lambda", ("i", "int"), ("j", "int"), ("western", "bool"), ("block",
        ("let", "resolved", "QTextCharFormat", ("QTextCharFormat::QTextCharFormat", "f")),
        ("ScriptFonts::apply", "fonts", "resolved", "western"),
        ("if", ("QTextFormat::operator!=", "resolved", "before"),
         ("QList::append", "runs", ("fields", ("+", "base", "i"), ("+", "base", "j"), "resolved"))))))
    return f"""
Record Fragment := fragment {{
  validFragment:bool; fragmentBase:Argument; fragmentLength:Argument;
  fragmentText:string; fragmentFormat:CharFormat
}}.
Record FormatChange := changeFace {{ atFrom:nat; atTo:nat; newFace:CharFormat }}.
Definition directFormat f := {plain_test}.
Definition appendIfChanged old a z f :=
  if formatEqual f old then [] else [changeFace a z f].
Definition changedRun d f old base v :=
  let resolved:=applyFace d f (west v) in
  appendIfChanged old (base+beginAt v) (base+stopAt v) resolved.
Definition formatChanges d frag from_ to_ f :=
  if validFragment frag then
    match fragmentBase frag,from_,to_,fragmentLength frag with
    | Offset b,Offset a,Offset z,Offset n=>
      if {reject} then [] else
      let old:=fragmentFormat frag in
      if directFormat f then appendIfChanged old a z f else
      let resolved:=forFormat d f in
      flat_map (changedRun resolved f old b)
        (scriptRuns (units (fragmentText frag)) (Offset (a-b)) (Offset (z-b)))
    | _,_,_,_=>[]
    end
  else [].
"""


def input_program(m):
    limit, plain, resolve, scan = m["Formatting::resolveInput"]
    size = ("QString::size", "text")
    expect(limit, ("if", (">=", size, ("intMax",)), ("return",)))
    tag, test, direct = plain
    expect((tag, direct), ("if", ("block", ("emitRun", "0", ("int", size), "style"), ("return",))))
    fast = lower(test, {
        ("QString::isEmpty", "text"): "(vacant text)",
        ("Markdown::supportsScriptFont", "style"): "(supportsScript style)",
        ("FontMeta::usesFallback", "style"): "(usesFallback style)",
        ("FontMeta::hasQueue", "style"): "(hasQueue style)"})
    expect(resolve, ("let", "fonts", "const ScriptFonts", ("ScriptFonts::forFormat", "defaults", "style")))
    expect(scan, ("scriptRuns", "text", "0", size,
        ("lambda", ("first", "int"), ("stop", "int"), ("western", "bool"), ("block",
          ("let", "resolved", "QTextCharFormat", ("QTextCharFormat::QTextCharFormat", "style")),
          ("ScriptFonts::apply", "fonts", "resolved", "western"),
          ("emitRun", "first", "stop", "resolved")))))
    return f"""
Definition emitInput d f v := changeFace (beginAt v) (stopAt v) (applyFace d f (west v)).
Definition fastInput (text:Text) style := {fast}.
Definition resolveInput intMax text style defaults :=
  if Nat.leb intMax (length text) then [] else
  if fastInput text style then [changeFace 0 (length text) style] else
  let d:=forFormat defaults style in
  map (emitInput d style) (scriptRuns text (Offset 0) (Offset (length text))).
"""


def preference_program(m):
    def setting(key):
        return ("PreferenceStore::value", ("preferences",), ("QString::QString", '"' + key + '"'),
                ("default", "const QVariant"))

    queue, legacy, clean, fallback, last, result = m["ScriptFonts::defaults"]
    expect(queue, ("let", "primary", "QStringList", ("QVariant::toStringList", setting("fontQueue"))))
    tag, test, old = legacy
    expect((tag, old), ("if", ("QList::operator<<", "primary", ("QVariant::toString", setting("font")))))
    empty = ("QList::isEmpty", "primary")
    legacy_test = lower(test, {
        empty: "(vacant q)",
        ("PreferenceStore::contains", ("preferences",), ("QString::QString", '"font"')): "(legacyPresent prefs)"})
    expect(clean, ("QList::removeAll", "primary", ("QString::QString",)))
    expect(fallback, ("if", empty, ("QList::operator=", "primary", ("QFont::families", "fallback"))))
    expect(last, ("if", empty, ("QList::append", "primary",
                 ("QFontInfo::family", ("QFontInfo::QFontInfo", "fallback")))))
    expect(result, ("return", ("fields", "primary", ("QVariant::toString", setting("englishFontOverride")))))

    direct, resolve, extend, ret = m["ScriptFonts::metricFamilies"]
    tag, test, fast = direct
    expect((tag, fast), ("if", ("return", ("QVariant::toStringList", ("QTextCharFormat::fontFamilies", "f")))))
    direct_test = lower(test, {("FontMeta::hasQueue", "f"): "(hasQueue f)",
                               ("FontMeta::usesFallback", "f"): "(usesFallback f)"})
    expect(resolve, ("let", "resolved", "ScriptFonts", ("ScriptFonts::forFormat", "f")))
    primary = ("ScriptFonts::primary", "resolved")
    english = ("ScriptFonts::english", "resolved")
    tag, test, add = extend
    expect((tag, add), ("if", ("QList::append", primary, english)))
    extra = lower(test, {("QString::isEmpty", english): "(vacant e)",
        ("QListSpecialMethods::contains", primary, english, ("default", "Qt::CaseSensitivity")): "(containsName q e)"})
    expect(ret, ("return", ("QList::QList", primary)))
    return f"""
Record FontEnvironment := fontEnvironment {{
  savedQueue:Queue; legacyPresent:bool; legacyName:Text;
  savedEnglish:Text; fallbackQueue:Queue; fallbackName:Text
}}.
Fixpoint removeEmpty (q:Queue) : Queue :=
  match q with
  | []=>[]
  | x::xs=>if vacant x then removeEmpty xs else x::removeEmpty xs
  end.
Definition defaultFonts prefs :=
  let q:=savedQueue prefs in
  let q:=if {legacy_test} then q++[legacyName prefs] else q in
  let q:=removeEmpty q in
  let q:=if vacant q then fallbackQueue prefs else q in
  let q:=if vacant q then q++[fallbackName prefs] else q in
  fonts q (savedEnglish prefs).
Definition sameName (x y:Text) : {{x=y}}+{{x<>y}}.
Proof. repeat decide equality. Defined.
Fixpoint containsName (q:Queue) e :=
  match q with []=>false | x::xs=>if sameName x e then true else containsName xs e end.
Definition metricFamilies d f :=
  if {direct_test} then valueOr [] (familyProperty f) else
  let resolved:=forFormat d f in
  let q:=primaryNames resolved in let e:=englishName resolved in
  if {extra} then q++[e] else q.
"""


def insert_program(body):
    # The JSON form makes the unevaluated QT_NO_DEBUG assertion explicit.
    guard, env, call = body
    expect(early(guard, None), ("!", ("cursor.document",)))
    expect(expr(init(env, "defaults", "const ScriptFonts")), ("defaults", ((("cursor.document",), "defaultFont"),)))
    invoke, text, style, defaults, handler = strip(call)["inner"]
    expect(list(map(expr, (invoke, text, style, defaults))), ["resolveInput", "text", "style", "defaults"])
    expect(handler["kind"], "LambdaExpr")
    record, cursor, source, action = handler["inner"]
    expect((expr(cursor), expr(source)), ("cursor", "text"))
    expect([f["type"]["qualType"] for f in record["inner"] if f["kind"] == "FieldDecl"],
           ["QTextCursor &", "const QString &"])
    operator, = (n for n in record["inner"] if n.get("name") == "operator()")
    expect([(p["name"], p["type"]["qualType"]) for p in operator["inner"] if p["kind"] == "ParmVarDecl"],
           [("first", "int"), ("stop", "int"), ("format", "const QTextCharFormat &")])
    insert, assertion = action["inner"]
    expect(expr(insert), ("cursor.insertText", ("text.mid", "first", ("-", "stop", "first")), "format"))
    disabled = strip(assertion)
    expect(disabled["kind"], "CXXStaticCastExpr")
    check, = disabled["inner"]
    expect((check["opcode"], expr(check["inner"][0])), ("&&", False))
    return """
Definition insertion text change :=
  (selected text (atFrom change) (atTo change-atFrom change),newFace change).
Definition insertProse intMax (attached:bool) text style prefs :=
  if attached then
    map (insertion text) (resolveInput intMax text style (defaultFonts prefs))
  else [].
"""


def dispatch_program(m):
    # Keep original signed positions for the existing caller-supplied
    # entries. Only the suffix produced by appendTextFormats is unsigned.
    def sequence(loop, name, collection, fields):
        expect(loop[:3], ("each", name, collection))
        expect(loop[3][0], "block")
        effects = []
        for call, receiver, field, *extra in loop[3][1:]:
            expect(receiver, "edit")
            value = fields[field]
            if call == "QTextCursor::setPosition":
                mode, = extra
                operation = {("default", "QTextCursor::MoveMode"): "SetPoint",
                             "QTextCursor::MoveMode::KeepAnchor": "KeepTo"}[mode]
            else:
                expect(extra, [])
                operation = {"QTextCursor::setCharFormat": "SetChars",
                             "QTextCursor::setBlockCharFormat": "SetBlock"}[call]
            effects.append(f"{operation} ({value})")
        return "::".join(effects + ["nil"])

    each, = m["Markdown::setFormats"]
    chars = sequence(each, "change", "changes", {
        ("Markdown::FormatChange::from", "change"): "rawFrom c",
        ("Markdown::FormatChange::to", "change"): "rawTo c",
        ("Markdown::FormatChange::format", "change"): "rawStyle c"})
    guard, open_block, dispatch, each, close = m["Markdown::applyFormats"]
    tag, test, stop = guard
    expect((tag, stop), ("if", ("return",)))
    early_exit = lower(test, {("QList::isEmpty", "changes"): "(vacant changes)",
                              ("QList::isEmpty", "markers"): "(vacant markers)"})
    expect((open_block, dispatch, close), (("QTextCursor::beginEditBlock", "edit"),
        ("Markdown::setFormats", "edit", "changes"), ("QTextCursor::endEditBlock", "edit")))
    markers = sequence(each, "marker", "markers", {
        ("std::pair::first", "marker"): "fst m",
        ("std::pair::second", "marker"): "snd m"})
    return f"""
Record RawChange := rawChange {{ rawFrom:Argument; rawTo:Argument; rawStyle:CharFormat }}.
Definition ParagraphMark := (Argument*CharFormat)%type.
Inductive CursorOp :=
| BeginBlock | EndBlock | SetPoint (p:Argument) | KeepTo (p:Argument)
| SetChars (f:CharFormat) | SetBlock (f:CharFormat).
Definition setFormats (changes:list RawChange) :=
  flat_map (fun c=>{chars}) changes.
Definition markFormats (markers:list ParagraphMark) :=
  flat_map (fun m=>{markers}) markers.
Definition applyFormats (changes:list RawChange) (markers:list ParagraphMark) :=
  if {early_exit} then [] else
  BeginBlock :: (setFormats changes ++ markFormats markers ++ [EndBlock]).
"""


def extract_script_face():
    source = read_sources()
    body = methods("editor/formatting.h", "Formatting", {"insertProse": 3})["insertProse"]
    return (style_program(source) + scan_program(source) + append_program(source) +
            input_program(source) + preference_program(source) + insert_program(body) +
            dispatch_program(source))
