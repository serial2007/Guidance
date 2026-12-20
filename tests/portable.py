"""Move a portable export away from its mounted atlas in an isolated profile."""
import base64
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
    version = "2026122001"

    def write(path, **meta):
        path.write_text(json.dumps(dict(meta, version=version)), encoding="utf-8")

    def export(path, *args, ok=True):
        result = subprocess.run([exe, "--cli", "portable", path, "--notebook", book, *args],
                                cwd=home, env=env, capture_output=True, timeout=20)
        assert (result.returncode == 0) == ok, (result.stdout, result.stderr)
        report = json.loads(result.stdout)
        assert report["ok"] == ok, report
        assert not list(home.glob(".guidance-portable-*"))
        return report

    write(book / "notebook.json", atlases=[dict(directory="main/same"), dict(mount="../same", parent="a")])
    write(local / "atlas.json", id="a", title="Shelf", items=[])
    write(mount / "atlas.json", id="b", title="外部图鉴", readOnly=True, items=[
        dict(file="folder/child.md", id="c", title="Child"),
        dict(file="secret.md", id="s", title="Secret", private=True),
        dict(file="secret/page.md", id="p", title="Private child")])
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
    tags = json.dumps([dict(block=0, images=[[0, link, 90]])]).encode()
    style = local / "README.md.html"
    style.write_bytes((f'<!-- Guidance file version="{version}" sha256="{hashlib.sha256(md).hexdigest()}" -->\n'
                       f'<html><body><img src="{link}"><a href="../../../same/folder/child.md#one">test</a>'
                       f'</body></html>\n<!--Guidance:{base64.b64encode(tags).decode()}-->').encode())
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
    refs = json.loads((moved / "notebook.json").read_bytes())["atlases"]
    assert refs[1] == dict(directory="main/same-2", parent="a")
    atlas = moved / refs[1]["directory"]
    assert json.loads((atlas / "atlas.json").read_bytes())["readOnly"]
    assert (atlas / "folder/child.md").read_bytes() == b"[home](../../same/README.md)\n"
    assert (atlas / "assets/a b.png").read_bytes() == b"image"
    assert (atlas / "assets/paper.pdf").read_bytes() == b"pdf"
    body = (moved / "main/same/README.md").read_bytes()
    assert body == md.replace(b"../../../same/", b"../same-2/"), body
    rich = (moved / "main/same/README.md.html").read_bytes()
    assert hashlib.sha256(body).hexdigest().encode() in rich
    assert b'src="../same-2/assets/a%20b.png"' in rich and b'href="../same-2/folder/child.md#one"' in rich
    tail = json.loads(base64.b64decode(rich.split(b"<!--Guidance:")[1][:-3]))
    assert tail[0]["images"][0] == [0, "../same-2/assets/a%20b.png", 90]


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        test(Path(sys.argv[1]).resolve(), Path(folder).resolve())
