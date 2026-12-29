"""Import the source-row branch only, leaving rich serialization external."""
if __package__:
    from .viewport import editor_declaration, expr, unique, checked, walk, strip
else:
    from viewport import editor_declaration, expr, unique, checked, walk, strip


def statements(method):
    name = method.split("::")[-1]
    kind = "FunctionDecl" if method.startswith("EditorInput::") else "CXXMethodDecl"
    record = editor_declaration("writingpage.h", method, kind, name)
    return unique(s for s in record["inner"] if s["kind"] == "CompoundStmt")["inner"]


def var(stmt, word):
    item, = stmt["inner"]
    checked(item.get("name") == word, word)
    return item["inner"][-1]


def source_flavor():
    init, plain, formatted, result = statements("EditorInput::sourceMime")
    checked(var(init, "mime")["kind"] == "CXXNewExpr" and expr(plain) == ("mime.setText", "text"),
            "plain source selection")
    cond, call = formatted["inner"]
    target, media, payload = strip(call)["inner"]
    checked(expr(cond) == "markdown" and expr(target) == "mime.setData" and
            expr(payload) == ("text.toUtf8",) and
            unique(t for t in walk(media) if t["kind"] == "StringLiteral")["value"] == '"text/markdown"',
            "Markdown flavor")
    checked(result["kind"] == "ReturnStmt" and expr(result["inner"][0]) == "mime", "clipboard result")


def source_capture():
    body = statements("WritingPage::selectionPlainText")
    visit = unique(n for stmt in body for n in walk(stmt) if n.get("kind") == "LambdaExpr")
    span, source, all_rows, any_row, read, separator = visit["inner"][-1]["inner"]
    pair, = span["inner"]
    checked(pair["kind"] == "DecompositionDecl" and
            [n["name"] for n in pair["inner"] if n["kind"] == "BindingDecl"] == ["start", "end"]
            and expr(pair["inner"][0]) == "slice.text", "projected text span")
    checked(expr(var(source, "source")) == ("sourceLine", "b"), "literal classification")
    for assign, op, dest in ((all_rows, "&=", "value.onlySource"), (any_row, "|=", "value.hasSource")):
        checked(assign["opcode"] == op and tuple(map(expr, assign["inner"])) == (dest, "source"), dest)
    guard, literal, _formatted = read["inner"]
    command, = literal["inner"]
    test, append = command["inner"]
    checked(expr(guard) == "source" and expr(test) == ("<", "start", "end") and
            expr(append) == ("operator+=", "result", ("captureUnits", "doc", "start", ("-", "end", "start"))),
            "source must bypass character formats")
    condition, append = separator["inner"]
    checked(expr(condition) == "slice.separator" and strip(append)["kind"] == "CXXOperatorCallExpr"
            and expr(strip(append)["inner"][1]) == "result" and
            unique(t for t in walk(append) if t["kind"] == "CharacterLiteral")["value"] == 10,
            "selected paragraph separator")


def extract_clipboard():
    source_flavor()
    source_capture()
    cursor, document, value, dispatch, *_ = statements("WritingPage::selectionMime")
    checked(expr(var(cursor, "c")) == ("this.textCursor",) and
            expr(var(document, "doc")) == ("this.document",) and
            expr(var(value, "selection")) == ("this.selectionPlainText", "c"), "clipboard selection")
    condition, early = dispatch["inner"]
    checked(early["kind"] == "ReturnStmt" and expr(early["inner"][0]) ==
            ("sourceMime", "selection.text", "rich"), "literal copy must precede rich export")
    op, a, b = expr(condition)
    checked(op == "copySource", "copy admission")
    names = {"selection.hasSource":"some", "selection.onlySource":"every"}
    return f"""Require Import Kernel Paths EditRender.
Definition nativeClipboard (some every formatted:bool) (text:Text) (other:Mime) :=
  if copySource {names[a]} {names[b]} then
    mime text (if formatted then Some text else None) None None
  else other.
"""
