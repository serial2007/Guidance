"""Record which definitions a translator read, without granting them a proof.

The task-local sink matters: parallel extractors can read different members
of the same class. Only data from a successful translation is published.
"""
from contextvars import ContextVar
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
_sink = ContextVar("translation", default=None)


def capture(function):
    records = {}
    token = _sink.set(records)
    try:
        value = function()
        return value, sorted(records.values(), key=lambda r: (r["site"], r["name"]))
    finally:
        _sink.reset(token)


@lru_cache(maxsize=None)
def _contents(path):
    return path.read_bytes()


def observe(path, node, name, mode="method"):
    records = _sink.get()
    if records is None:
        return
    path = Path(path).resolve()
    loc = node.get("loc", {})
    loc = loc.get("spellingLoc", loc)
    offset = loc.get("offset")
    if offset is None or not path.is_relative_to(ROOT / "src"):
        return
    contents = _contents(path)
    # A name filtered by Clang can also match an included forward
    # declaration. Never attribute a foreign offset to this header.
    if loc.get("file") and Path(loc["file"]).resolve() != path:
        return
    if offset >= len(contents) or not contents.startswith(node["name"].split("(")[0].encode(), offset):
        return
    line = loc.get("line") or contents.count(b"\n", 0, offset) + 1
    column = loc.get("col") or offset - contents.rfind(b"\n", 0, offset)
    site = f"{path.relative_to(ROOT).as_posix()}:{line}:{column}"
    records[site, name] = {"site":site, "name":name, "mode":mode}
