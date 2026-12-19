"""Exercise the installed command syntax and IPC with an isolated Qt profile."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import zipfile


def test(exe, home):
    env = dict(os.environ, HOME=str(home), XDG_CONFIG_HOME=str(home / "config"),
               XDG_DATA_HOME=str(home / "data"), XDG_CACHE_HOME=str(home / "cache"),
               QT_QPA_PLATFORM="offscreen")
    book = home / ".Guidance"

    def run(*args, code=0, stdin=None):
        p = subprocess.run([exe, "--cli", *args], env=env, cwd=home, input=stdin,
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=15)
        assert p.returncode == code, (args, p.returncode, p.stdout, p.stderr)
        result = json.loads(p.stdout)
        assert result["ok"] == (code == 0), (args, result)
        return result

    def disk(*args, **kwargs):
        return run(*args, "--notebook", book, **kwargs)

    disk("init")
    disk("init", code=4)
    disk("list", "--limit", "-1", code=2)
    disk("create", "空", "--text", "a", "--stdin", code=2)
    disk("create", "空", "--stdin", stdin=b"\xff", code=2)
    a = disk("create", "第一章")["id"]
    b = disk("create", "第二章")["id"]
    source = "# 题目\r\n\r\n象征 abc abc\r\n"
    entry = disk("create", "章节", "--owner", a, "--stdin", stdin=source.encode())
    c = entry["id"]
    d = disk("create", "小节", "--parent", c)["id"]
    secret = disk("create", "私密", "--private", "--secret", "--parent", a)["id"]
    child = disk("create", "隐藏", "--owner", secret, "--private", "--text", "象征")["id"]
    disk("read", child, code=3)
    disk("append", child, "--text", "x", code=3)
    disk("create", "越界", "--parent", secret, code=3)
    assert len(disk("search", "象徵", "--private")["items"]) == 2
    assert [v["id"] for v in disk("search", "象徵")["items"]] == [c]
    assert disk("search", "象徵", "--exact")["items"] == []
    assert disk("search", "ABC")["items"][0]["id"] == c
    assert not disk("search", "ABC", "--case-sensitive")["items"]
    assert disk("list", "--limit", "1", "--offset", "1")["next"] == 2
    assert disk("read", c)["markdown"] == source
    disk("replace", c, "abc", "--text", "新", code=4)
    disk("replace", c, "abc", "--all", "--text", "新", "--if-match", entry["revision"])
    disk("write", c, "--text", "过期", "--if-match", entry["revision"], code=4)
    assert disk("read", c)["markdown"] == source.replace("abc", "新")
    fragment = home / "追加.md"
    fragment.write_bytes("新增说明".encode())
    disk("append", c, "--input", fragment)
    assert disk("read", c)["markdown"].endswith("新 新\r\n新增说明")
    disk("move", c, "--parent", d, code=2)
    disk("move", c, "--owner", b)
    disk("rename", c, "章节二")
    assert disk("read", d)["entry"]["path"] == ["第二章", "章节二", "小节"]
    disk("export", "all.zip")
    with zipfile.ZipFile(home / "all.zip") as archive:
        content = archive.read("guidance.json").decode()
        assert "隐藏" not in content and "章节二" in content
    disk("export", "book.epub", "--root", b)
    assert zipfile.is_zipfile(home / "book.epub")
    if not sys.platform.startswith("linux"):
        return

    def window(process):
        end = time.monotonic() + 10
        while process.poll() is None and time.monotonic() < end:
            for w in run("windows")["windows"]:
                if w["window"].startswith(f"{process.pid}-"):
                    return w["window"]
            time.sleep(0.05)
        raise AssertionError("test window not registered")

    processes = []
    try:
        def launch(*args):
            proc = subprocess.Popen([exe, *args], env=env, cwd=home)
            processes.append(proc)
            return window(proc)

        first = launch()

        def live(*args, **kwargs):
            return run(*args, "--window", first, **kwargs)

        live("open", child, "--private", code=3)
        live("open", c, "--anchor", "题目")
        disk("append", c, "--text", "占用", code=4)
        assert live("find", "象徵")["selection"] == "象征"
        rev = live("read")["revision"]
        live("insert", "--text", "已改", "--if-match", rev)
        live("append", "--text", "过期", "--if-match", rev, code=4)
        assert "已改" in live("read")["markdown"] and "已改" not in disk("read", c)["markdown"]
        live("undo")
        assert "象征" in live("read")["markdown"]
        live("redo")
        live("save")
        assert "已改" in disk("read", c)["markdown"]
        live("source")
        live("append", "--stdin", stdin="\n\n新增".encode())
        live("render")
        live("save")
        assert disk("read", c)["markdown"].rstrip().endswith("新增")
        live("open", b)
        disk("replace", c, "新", "--all", "--text", "改")
        saved = disk("read", c)
        assert "改 改" in saved["markdown"] and "改增说明" in saved["markdown"]
        live("open", c)
        assert "改增说明" in live("read")["markdown"]
        reader = launch()
        assert run("open", c, "--window", reader)["readOnly"]
        run("insert", "--text", "只读", "--window", reader, code=4)
        note = home / "独立文件.txt"
        note.write_text("独立", encoding="utf-16")
        standalone = launch(note)
        run("append", "--text", "编辑", "--window", standalone)
        run("save", "--window", standalone)
        assert "独立编辑" in note.read_text(encoding="utf-16")
    finally:
        for proc in processes:
            proc.terminate()
            proc.wait(timeout=5)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        test(str(Path(sys.argv[1]).resolve()), Path(temp))
