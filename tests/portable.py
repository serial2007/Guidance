"""Move a portable export away from its mounted atlas in an isolated profile."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def test(exe, home):
    env = dict(os.environ, HOME=str(home), XDG_CONFIG_HOME=str(home / "config"),
               XDG_DATA_HOME=str(home / "data"), XDG_CACHE_HOME=str(home / "cache"),
               QT_QPA_PLATFORM="offscreen")
    book, mount = home / "book", home / "same"
    local = book / "main/same"
    local.mkdir(parents=True)
    (mount / "assets").mkdir(parents=True)
    (mount / "folder").mkdir()
    (mount / "secret").mkdir()
    # The index uses the current schema. The body fixture also has a signed style companion.
    version = "2026122001"
    current = json.loads(subprocess.check_output([exe, "--cli", "commands"], cwd=home, env=env))["formatVersion"]

    def write(path, version=current, **meta):
        path.write_text(json.dumps(dict(meta, version=version)), encoding="utf-8")

    def export(path, *args, ok=True):
        result = subprocess.run([exe, "--cli", "portable", path, "--notebook", book, *args],
                                cwd=home, env=env, capture_output=True, timeout=20)
        assert (result.returncode == 0) == ok, (result.stdout, result.stderr)
        report = json.loads(result.stdout)
        assert report["ok"] == ok, report
        assert not list(home.glob(".guidance-portable-*"))
        return report

    def record(folder, name, **data):
        path = folder / "assets/guidance" / (name + ".json")
        path.parent.mkdir(parents=True, exist_ok=True)
        write(path, **data)
        return path

    write(book / "notebook.json", layout="paths")
    binding = record(book, "same.mount", mount="../same", parent="main/same/README.md")
    header = record(local, "README.md", title="Shelf")
    mounted = record(mount, "README.md", title="外部图鉴", readOnly=True)
    item = record(mount, "folder/child.md", title="Child")
    record(mount, "secret.md", title="Secret", private=True)
    record(mount, "secret/page.md", title="Private child")
    (mount / "README.md").write_bytes(b'![same file](assets/a b.png "image")\n')
    (mount / "folder/child.md").write_bytes(b"[home](../../book/main/same/README.md)\n")
    (mount / "secret.md").write_bytes(b"private")
    (mount / "secret/page.md").write_bytes(b"private child")
    asset = mount / "assets/a b.png"
    asset.write_bytes(b"image")
    (mount / "assets/unrelated.png").write_bytes(b"unrelated")
    (mount / "assets/paper.pdf").write_bytes(b"pdf")
    (home / "outside.txt").write_bytes(b"other files must stay outside")
    link = "../../../same/assets/a%20b.png"
    md = (f"\ufeff![image]({link})\r\n[chapter](../../../same/folder/child.md#one)\r\n"
          "[pdf](../../../same/assets/paper.pdf?a=1&b=2#page=3)\r\n"
          "[outside](../../../outside.txt)\r\n"
          "`![example](assets/missing.png)`\r\n~~~\r\n![example](assets/missing.png)\r\n~~~\r\n").encode()
    (local / "README.md").write_bytes(md)
    style = mount / "folder/child.md.html"
    child = (mount / "folder/child.md").read_bytes()
    style.write_bytes((f'<!-- Guidance file version="{version}" sha256="{hashlib.sha256(child).hexdigest()}" -->\n'
                       '<html><body><p align="right"><a href="../../book/main/same/README.md">home</a></p>'
                       '</body></html>\n<!--Guidance:W10=-->').encode())
    dest = home / "copy"
    dest.mkdir()
    report = export(dest)
    assert report["mounts"] == 1 and report["entries"] == 4 and report["externalLinks"] == 1, report
    assert not any(p.name.startswith("secret") for p in dest.rglob("*"))
    assert not any(p.name in {"unrelated.png", "outside.txt"} for p in dest.rglob("*"))
    assert (local / "README.md").read_bytes() == md
    export(dest, ok=False)
    export(book / "copy", ok=False)
    export(mount / "copy", ok=False)
    assert not (mount / "copy").exists()
    # Never publish a partially synchronized mixture of incompatible versions.
    for index in (book / "notebook.json", binding, header, mounted, item):
        before = index.read_bytes()
        metadata = json.loads(before)
        write(index, **dict(metadata, version="99999999"))
        export(home / "unsupported", ok=False)
        assert not (home / "unsupported").exists()
        index.write_bytes(before)
    legacy = local / "atlas.json"
    write(legacy, id="a", title="Shelf", items=[])
    export(home / "mixed", ok=False)
    assert not (home / "mixed").exists()
    legacy.unlink()
    full = home / "full"
    export(full, "--private")
    assert (full / "main/same-2/secret/page.md").read_bytes() == b"private child"
    bad = home / "failed"
    asset.unlink()
    export(bad, ok=False)
    assert not bad.exists()
    asset.write_bytes(b"image")
    if os.name != "nt":
        asset.unlink()
        asset.symlink_to(home / "outside.txt")
        export(bad, ok=False)
        assert not bad.exists()
        asset.unlink()
        asset.write_bytes(b"image")
    child = mount / "folder/child.md"
    child.rename(mount / "folder/child.bak")
    export(bad, ok=False)
    assert not bad.exists()
    (mount / "folder/child.bak").rename(child)
    style.write_bytes(b"stale")
    bad.mkdir()
    export(bad, ok=False)
    assert not list(bad.iterdir())
    book.rename(home / "old")
    mount.rename(home / "old-mount")
    moved = home / "moved"
    dest.rename(moved)
    index = json.loads((moved / "notebook.json").read_bytes())
    assert index["version"] == current
    assert "atlases" not in index and not list(moved.rglob("*.mount.json"))
    atlas = moved / "main/same-2"
    for folder in (moved / "main/same", atlas):
        header = folder / "assets/guidance/README.md.json"
        record = json.loads(header.read_bytes())
        assert record["version"] == current and "items" not in record
    assert record["parent"] == "main/same/README.md" and record["readOnly"]
    styled = (atlas / "folder/child.md").read_bytes()
    assert b"text-align:right" in styled and b"../../same/README.md" in styled
    assert not list(moved.rglob("*.md.html"))
    assert (atlas / "assets/a b.png").read_bytes() == b"image"
    assert (atlas / "assets/paper.pdf").read_bytes() == b"pdf"
    body = (moved / "main/same/README.md").read_bytes()
    assert body == md.replace(b"../../../same/", b"../same-2/"), body


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        test(Path(sys.argv[1]).resolve(), Path(folder).resolve())
