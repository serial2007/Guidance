"""Exercise indexing, inherited privacy and version restore using a temporary profile."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def test(exe, home):
    book = home / "book"
    env = dict(os.environ, HOME=str(home), XDG_CONFIG_HOME=str(home / "config"),
               XDG_DATA_HOME=str(home / "data"), XDG_CACHE_HOME=str(home / "cache"),
               QT_QPA_PLATFORM="offscreen")

    def run(*args, code=0):
        p = subprocess.run([exe, "--cli", *args, "--notebook", book], env=env, cwd=home,
                           capture_output=True, timeout=25)
        assert p.returncode == code, (args, p.stdout, p.stderr)
        return json.loads(p.stdout)

    run("init")
    page = run("create", "公开", "--text", "网络\n计算机 网络 原理")["file"]
    hidden = run("create", "保密", "--secret", "--private")["file"]
    child = run("create", "后代", "--owner", hidden, "--private", "--text", "计算机 网络")["file"]
    assert run("index", "--rebuild")["indexed"] == 1
    assert run("index")["updated"] == 0
    assert run("index", "--private")["indexed"] == 3
    assert run("index", "--private")["updated"] == 0
    assert run("search", "网络 计算机", "--words")["items"][0]["file"] == page
    assert run("search:context", "网络 计算机", "--words")["items"][0]["line"] == 2
    assert len(run("search:context", "网络")["items"]) == 2
    assert len(run("search", "计算机", "--private")["items"]) == 2
    assert not run("search", "后代")["items"]
    run("history", child, code=3)
    run("index", "--clear-private")
    assert run("index", "--private")["updated"] == 2
    run("index", "--clear-private", "--private", code=2)
    run("write", page, "--text", "第二版")
    assert run("search", "第二版")["items"][0]["file"] == page
    assert run("index")["updated"] == 1
    versions = run("history", page)["versions"]
    assert len(versions) == 1
    vid = versions[0]["id"]
    run("restore", page, vid, "--if-match", "bad", code=4)
    run("restore", page, vid)
    assert "计算机" in run("read", page)["markdown"]
    assert not run("check")["items"]
    original = book / "main/公开/README.md"
    original.write_text("外部修改", encoding="utf-8")
    assert run("search", "外部修改")["items"][0]["file"] == page
    assert run("check")["items"][0]["issue"] == "integrity"


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        test(Path(sys.argv[1]).resolve(), Path(tmp))
