"""Identify just the trusted TeX interfaces. No parser or renderer bodies."""
import json
from pathlib import Path
import subprocess


def declarations(build, commands, folder):
    root = Path(__file__).resolve().parents[1]
    api = {}
    # The contract covers expansion and typesetting only. In particular
    # calls made by the editor, formula metadata and Markdown fences remain live.
    for base, operation in (("texinput", "expand"), ("texsvg", "svg")):
        unit = root / "src/document" / (base + ".cpp")
        header = unit.with_suffix(".h")
        flags, = [args for path, args in commands if path == unit]
        cmd = [x for x in flags if x not in ("-c", str(unit))]
        cmd += ["-Wno-pragma-once-outside-header", "-x", "c++", "-fsyntax-only",
                "-Xclang", "-ast-dump=json", "-Xclang", "-ast-dump-filter=Formula::TeX", header]
        tree = json.loads(subprocess.check_output(cmd, cwd=build, text=True))
        if (tree.get("kind") != "NamespaceDecl" or tree.get("name") != "TeX" or
                Path(tree["loc"]["file"]).resolve() != header):
            raise ValueError(f"Unbound TeX declaration in {header}")
        exported = [f for f in tree["inner"] if f.get("kind") == "FunctionDecl" and f["name"] == operation]
        if not exported:
            raise ValueError(f"Missing renderer operation in {header}")
        for f in exported:
            key = f["mangledName"]
            if key in api or any(n.get("kind") == "CompoundStmt" for n in f.get("inner", ())):
                raise ValueError(f"TeX interface is not a unique declaration: {key}")
            api[key] = dict(header=str(header.relative_to(root)), unit=str(unit),
                            name=operation, signature=f["type"]["qualType"])
    with (folder/"qt-symbols.tsv").open("a") as stream:
        for key, method in sorted(api.items()):
            print("tex",key,method["unit"],sep="\t",file=stream)
    return api


def bind(api, report):
    calls = json.loads((report/"library-contracts.json").read_text())
    result = {key:dict(value, calls=[]) for key,value in api.items()}
    for key, row in calls.items():
        if row.get("scope") != "tex":
            continue
        name = row["name"]
        if result[name]["unit"] != row["origin"] or row["storage"]:
            raise ValueError(f"Unbound or misclassified TeX operation: {name}")
        result[name].update(calls=row["calls"], symbol=int(key))
    return result
