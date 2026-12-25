"""Regenerate from https://registry.npmjs.org/prismjs/-/prismjs-1.30.0.tgz."""
import hashlib
import json
from pathlib import Path
import sys
import tarfile

archive = Path(sys.argv[1])
if hashlib.sha256(archive.read_bytes()).hexdigest() != "ac16a9106a28c53b6a6313993c816a3a02525fdfefd7614fc1703df915a9fc11":
    raise ValueError("Expected prismjs 1.30.0")
root = Path(__file__).resolve().parent
out = root.parent / "languagedata" / "syntax"
out.mkdir(parents=True, exist_ok=True)
with tarfile.open(archive) as tar:
    def read(name):
        return tar.extractfile("package/" + name).read().decode()

    def array(value):
        return [value] if isinstance(value, str) else value

    languages = json.loads(read("components.json"))["languages"]
    grammar = {}
    for name, info in languages.items():
        if name == "meta":
            continue
        if isinstance(info, str):
            info = {}
        grammar[name] = {
            "requires": array(info.get("require", [])),
            "aliases": array(info.get("alias", [])),
            "source": read(f"components/prism-{name}.min.js"),
        }
    (root / "LICENSE").write_text(read("LICENSE"), encoding="utf8")
    # QJSEngine escapes a slash twice in RegExp.source. Clone the RegExp
    # directly so greedy matches (notably // comments) survive recompilation.
    core = read("components/prism-core.min.js").replace(
        'RegExp(v.pattern.source,x+"g")', 'RegExp(v.pattern,x+"g")')
    (out / "core.js").write_text(core, encoding="utf8")
    (out / "grammars.json").write_text(json.dumps(grammar, ensure_ascii=False), encoding="utf8")
