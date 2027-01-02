"""Generate the typed Rocq call domain for the native C++ build.

Use the conservative editor closure only as a work queue. Include functions
outside it too. A missing edge from a virtual call or a signal handler must
not remove a function or merge a callback's parameters into its parent.
"""
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import sys
import subprocess
if __package__:
    from .scope import BUILD, ROOT, routes, source_stamp
else:
    from scope import BUILD, ROOT, routes, source_stamp


def qt_writer(callee):
    if not callee or "::" not in callee:
        return False
    owner, name = callee.rsplit("::", 1)
    if owner == "QTextCursor":
        return name.startswith(("insert", "delete", "removeSelectedText", "merge",
                                "setBlock", "setCharFormat", "createList"))
    if owner == "QTextDocument":
        return name in {"setPlainText", "setHtml", "setMarkdown", "clear", "undo", "redo"}
    if owner == "QTextTable":
        return name.startswith(("setFormat", "insert", "remove", "append", "resize", "merge", "split"))
    if owner == "QTextTableCell":
        return name == "setFormat"
    if owner == "QTextFrame":
        return name == "setFrameFormat"
    if owner == "QTextList":
        return name in {"add", "remove", "setFormat"}
    return owner in {"QPlainTextEdit","QTextEdit"} and (name.startswith(("insert","append")) or name in {
        "setPlainText", "setText", "setHtml", "setMarkdown", "clear", "cut", "paste", "undo",
        "redo", "setAlignment", "mergeCurrentCharFormat", "setCurrentCharFormat",
        "keyPressEvent", "inputMethodEvent", "dropEvent"})


def flatten(records):
    def walk(site, f):
        yield site, f
        for part in f["callbacks"]:
            yield from walk(part["definition"], part)
    for site, f in records.items():
        yield from walk(site, f)


def clean(s):
    return re.sub(r'[^A-Za-z0-9]+', '_', s).strip("_") or "unnamed"


def code(s):
    return hashlib.sha256(s.encode()).hexdigest()[:12]


def native_type(t):
    t = t.replace(str(ROOT)+"/", "")
    return re.sub(r'(:[0-9]+){2}\)', ')', t)


def type_name(t):
    t = native_type(t)
    return "C_" + clean(t)[:48] + "_" + code(t)


def kind(t, scope=""):
    if t == "Action" and scope.startswith("DelimiterKernel::"):
        return "DelimiterAction"
    if t == "Key" and scope.startswith("DelimiterKernel::"):
        return "DelimiterKey"
    if t == "Stage" and scope.startswith("DelimiterKernel::"):
        return "DelimiterStage"
    if t == "Size":
        return "Extent"
    if t in {"QString", "QStringView", "const QString &", "const QStringView &"}:
        return "Textual"
    if t in {"int", "qsizetype", "size_t", "unsigned", "unsigned int", "long", "qint64",
             "quint64", "unsigned long long", "long long", "qint32", "quint32"}:
        return "Integer"
    if t == "bool":
        return "Boolean"
    if t == "QChar":
        return "Unit16"
    if t in {"QTextCursor", "const QTextCursor &"}:
        return "CursorValue"
    return "(External " + type_name(t) + ")"


def collect(records):
    publication = routes(records, {"SourceEdit::Edit::install"})
    writers = {name for f in records.values() for _, name in f["calls"] if qt_writer(name)}
    # Editing a persistent draft does not call install until a reader
    # asks for a contiguous snapshot. Include those independent roots.
    drafts = {"SourceEdit::Edit::applyText", "UndoHistory::applyText", "UndoHistory::projectInput",
              "SourceEdit::InputRange::record", "SourceFormat::OriginRuns::replace",
              "SourceFormat::OriginRuns::describe", "SourceFormat::OriginRuns::annotate"}
    closure = routes(records, writers | drafts | {"SourceEdit::Edit::install"})
    flattened = list(flatten(records))
    symbols = [f["symbol"] for _, f in flattened]
    if not all(symbols) or len(set(symbols)) != len(symbols):
        raise ValueError("native definition identity is not unique")
    counts = Counter(clean(f["name"]) for _, f in flattened)
    result = {}
    for site, f in flattened:
        base = clean(f["name"])
        key = "F_" + base
        if counts[base] != 1:
            key += "_" + code(f["symbol"])
        if key in result:
            raise ValueError("duplicate Rocq name " + key)
        enters = any(t in publication and t.startswith("SourceEdit::Edit::")
                      for _, t in f["calls"]) and not f["name"].startswith("SourceEdit::Edit::")
        qt = any(t in writers for _, t in f["calls"])
        draft = f["name"] in drafts or any(t in drafts for _,t in f["calls"])
        outer = "definition" not in f
        related = f["name"] in closure or any(t in closure for _,t in f["calls"])
        params = [(p["name"],native_type(p["type"])) for p in f["parameters"]]
        if f["receiver"]:
            params.insert(0, ("self", native_type(f["receiver"])))
        result[key] = dict(name=f["name"], site=site, outer=outer, publish=enters, qt=qt, draft=draft,
                           related=related, params=params, independent=f["direct"],
                           signature=native_type(f["type"]), symbol=f["symbol"],
                           extent=f["extent"], digest=f["digest"])
    return dict(sorted(result.items()))


def report(entries):
    for proof in sorted((ROOT/"formal").glob("*.v")):
        # This column is only a cross-reference. Neither names in a file
        # nor counts of obligations can certify the corresponding effects.
        for key in set(re.findall(r'\bF_[a-zA-Z0-9_]+',proof.read_text())):
            if key in entries:
                entries[key].setdefault("mentioned_in",[]).append(proof.name)
    for outer in [True,False]:
        group = [r for r in entries.values() if r["outer"]==outer]
        print("Functions" if outer else "Callback bodies", len(group),
              "direct candidates", sum(r["publish"] or r["qt"] or r["draft"] for r in group),
              "all candidates", sum(r["related"] for r in group))
    (BUILD/"formal-entries.json").write_text(json.dumps(entries, ensure_ascii=False, indent=1))


def native_entries(entries):
    types = sorted({t for r in entries.values() for _,t in r["params"]
                    if kind(t,r["name"]).startswith("(External ")})
    if len(set(map(type_name,types))) != len(types):
        raise ValueError("native type identity is not unique")
    out = [
        "(* Generated by formal/entries.py from the Linux Guidance target.",
        "   This enumerates calls. It does not certify their effects. *)",
        "From Corelib Require Import Lists.ListDef.",
        "Unset Elimination Schemes.",
        "Inductive NativeType : Set :="]
    out.extend("| " + type_name(t) for t in types)
    out[-1] += "."
    out.extend(["Inductive Kind : Set := Textual | Integer | Extent | Boolean | Unit16 | CursorValue",
                "                     | DelimiterKey | DelimiterStage | DelimiterAction",
                "                     | External (tag:NativeType).",
                "Inductive Entry : Set :="])
    out.extend("| " + key for key in entries)
    out[-1] += "."
    out.extend(["Set Elimination Schemes.", "Definition signature (e:Entry) : list Kind :=",
                "  match e with"])
    for key, row in entries.items():
        shape = "".join(kind(t,row["name"])+"::" for _,t in row["params"]) + "nil"
        out.append(f"  | {key} => {shape}")
    out.extend(["  end.", ""])
    return "\n".join(out)


def prepare_build():
    if not (BUILD/"build.ninja").exists():
        subprocess.run(["cmake","-S",str(ROOT),"-B",str(BUILD),"-G","Ninja"], check=True)


def generate(path):
    prepare_build()
    cache = BUILD/"formal-scope.json"
    stamp = BUILD/"formal-scope.stamp"
    includes = BUILD/"formal-includes.json"
    if not (cache.exists() and includes.exists() and stamp.exists() and
            stamp.read_text()==source_stamp()+" "+hashlib.sha256(cache.read_bytes()).hexdigest()+
            " "+hashlib.sha256(includes.read_bytes()).hexdigest()):
        subprocess.run([sys.executable,"-B",str(ROOT/"formal/scope.py")],check=True)
    db = json.loads(cache.read_text())
    entries = collect(db)
    report(entries)
    result = native_entries(entries)
    if path:
        Path(path).parent.mkdir(parents=True,exist_ok=True)
        Path(path).write_text(result)
    return result


TARGET = BUILD/"formal"/"NativeEntries.v"


def extract_entries():
    return generate(TARGET)


if __name__ == "__main__":
    if sys.argv[1:] not in ([],["--write"]):
        raise SystemExit("usage: python3 -B formal/entries.py [--write]")
    extract_entries()
    print(TARGET)
