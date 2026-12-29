"""Exercise the installed command syntax and IPC with an isolated Qt profile."""
import json
import hashlib
import os
import shutil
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

    def records(folder, kind):
        return sorted((folder / "assets/guidance").glob(f"*.{kind}.json"))

    version = run("--version")["version"]
    text = subprocess.check_output([exe, "--version"], cwd=home, env=env, timeout=5)
    assert text == (version + "\n").encode() and not book.exists()
    capabilities = run("commands")
    assert capabilities["version"] == version
    version = capabilities["formatVersion"]
    disk("init")
    assert json.loads((book / "notebook.json").read_bytes())["version"] == version
    assert any(Path(n["path"]) == book and n["available"] for n in run("notebooks")["notebooks"])
    assert {"locate", "actions", "tasks", "backlinks", "batch"} <= {x["name"] for x in capabilities["commands"]}
    assert b"--html" in subprocess.check_output([exe, "--cli", "help", "read"], env=env)
    assert run("info", "--notebook", book / "notebook.json")["count"] == 0
    disk("init", code=4)
    fresh = [disk("create", "未命名") for _ in range(3)]
    assert [r["entry"]["title"] for r in fresh] == ["未命名", "未命名 2", "未命名 3"]
    disk("rename", fresh[-1]["file"], "未命名", code=4)
    for item in fresh:
        assert not (book / item["file"]).parent.joinpath("assets").exists()
        disk("delete", item["file"])
    disk("list", "--limit", "-1", code=2)
    disk("create", "空", "--text", "a", "--stdin", code=2)
    disk("create", "空", "--stdin", stdin=b"\xff", code=2)
    # Physical separators belong to their original occurrence, even when
    # another line has exactly the same Markdown after normalization.
    for initial, needle, value, expected in [
        ("head\r\nsame\nsame\r\ntail\r\n", "head\nsame\n", "head\n", "head\r\nsame\r\ntail\r\n"),
        ("ab\rX\ncd", "X", "", "ab\r\n\ncd"),
        ("a😀b\r\nend\n", None, "a😁b\nend\n", "a😁b\r\nend\n"),
        ("old\r\n相同\n相同\r\nend\n", None, "new\n相同\n相同\nfin\n", "new\r\n相同\n相同\r\nfin\n")
    ]:
        spelling = disk("create", "换行", "--text", initial)["file"]
        if needle is None:
            disk("write", spelling, "--text", value)
        else:
            disk("replace", spelling, needle, "--text", value)
        assert (book / spelling).read_bytes() == expected.encode()
        disk("delete", spelling)
    for header in (b"", b"\xef\xbb\xbf"):
        spelling = disk("create", "签名", "--text", "p\ufefftext")["file"]
        path = book / spelling
        path.write_bytes(header + "p\ufefftext".encode())
        disk("replace", spelling, "p", "--text", "")
        assert path.read_bytes() == b"\xef\xbb\xbf" + "\ufefftext".encode()
        assert disk("read", spelling)["markdown"] == "\ufefftext"
        disk("delete", spelling)
    a = disk("create", "第一章")["file"]
    b = disk("create", "第二章")["file"]
    source = "# 题目\r\n\r\n象征 abc abc\r\n"
    entry = disk("create", "章节", "--owner", a, "--stdin", stdin=source.encode())
    c = entry["file"]
    d = disk("create", "小节", "--parent", c)["file"]
    index_path = book / "notebook.json"
    meta = book / "main/第一章/assets/guidance/README.md.json"
    assert not meta.parent.exists() and not (book / "main/第二章/assets").exists()
    assert "id" not in entry and "sourcePath" not in entry
    meta.parent.mkdir(parents=True)
    meta.write_text(json.dumps({"version": version}), encoding="utf8")
    assert "atlases" not in json.loads(index_path.read_bytes())
    original = meta.read_bytes()
    protected = json.loads(original)
    protected["readOnly"] = True
    meta.write_text(json.dumps(protected, ensure_ascii=False), encoding="utf-8")
    assert disk("locate", d)["locked"] and disk("read", c)["entry"]["readOnly"]
    assert not disk("locate", b)["locked"]
    disk("append", d, "--text", "x", code=4)
    disk("write", c, "--text", "x", code=4)
    run("write", "--standalone", disk("locate", d)["absolutePath"], "--text", "x", code=4)
    disk("create", "不允许", "--parent", c, code=4)
    disk("delete", a, "--recursive", code=4)
    assert disk("read", c)["markdown"] == source
    meta.write_bytes(original)
    secret = disk("create", "私密", "--private", "--secret", "--parent", a)["file"]
    child = disk("create", "隐藏", "--owner", secret, "--private", "--text", "象征")["file"]
    disk("read", child, code=3)
    disk("append", child, "--text", "x", code=3)
    disk("create", "越界", "--parent", secret, code=3)
    assert disk("info")["count"] == 4 and disk("info", "--private")["count"] == 6
    hidden = disk("locate", child, "--private")
    disk("locate", "--file", "隐藏", code=3)
    disk("read", "--path", hidden["absolutePath"], code=3)
    run("read", "--standalone", hidden["absolutePath"], code=3)
    disk("delete", a, "--recursive", code=4)
    assert disk("read", a)["entry"]["file"] == a
    assert len(disk("search", "象徵", "--private")["items"]) == 2
    assert [v["file"] for v in disk("search", "象徵")["items"]] == [c]
    assert disk("search", "象徵", "--exact")["items"] == []
    assert disk("search", "ABC")["items"][0]["file"] == c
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
    c = disk("move", c, "--owner", b)["file"]
    c = disk("rename", c, "章节二")["file"]
    d = "main/第二章/章节二/小节.md"
    assert disk("read", d)["entry"]["path"] == ["第二章", "章节二", "小节"]
    found = disk("locate", "--file", "第二章/章节二")
    assert found["file"] == c and Path(found["absolutePath"]).is_file()
    assert disk("read", "--path", found["absolutePath"], "--start", "1", "--end", "1")["markdown"] == "# 题目\r\n"
    assert disk("search:context", "象徵")["items"][0]["line"] == 3
    note = ("# 测试\n- [ ] 一项 #项目/进行中\n```md\n- [ ] 忽略 #隐藏\n```\n"
            "[引用](../第二章/章节二.md#题目) ![图](assets/缺图.png)\n")
    sample = disk("create", "样例", "--text", note)["file"]
    assert disk("tags")["items"] == [{"tag": "项目/进行中", "count": 1}]
    assert disk("outline", sample)["items"][0]["text"] == "测试"
    assert disk("wordcount", sample)["lines"] == 6
    assert disk("backlinks", c)["items"][0]["file"] == sample
    assert disk("links", sample)["items"][0]["anchor"] == "题目"
    assert Path(disk("unresolved")["items"][0]["target"]) == book / "main/样例/assets/缺图.png"
    assert disk("check")["items"][0]["issue"] == "missingImage"
    tasks = disk("tasks", "--todo")["items"]
    assert len(tasks) == 1 and tasks[0]["line"] == 2
    disk("task", sample, "--line", "4", "--toggle", code=3)
    disk("task", sample, "--line", "2", "--done", "--if-match", tasks[0]["revision"])
    assert disk("tasks", "--done")["items"][0]["done"]
    disk("task", sample, "--line", "2", "--toggle", "--if-match", tasks[0]["revision"], code=4)
    twin = disk("copy", sample, "样例")["file"]
    assert disk("locate", "--file", "样例")["file"] == sample
    assert disk("locate", "--file", "样例 2")["file"] == twin
    disk("rename", twin, "样例", code=4)
    disk("create", "样例", code=4)
    batch = [["prepend", twin, "--text", "前言\n"], ["read", twin], ["read", child], ["delete", twin]]
    result = disk("batch", "--stdin", stdin=json.dumps(batch).encode(), code=3)
    assert result["failed"] == 2 and result["results"][1]["markdown"].startswith("前言")
    disk("delete", twin)
    disk("delete", sample)
    assert found["entry"]["file"] == "main/第二章/章节二.md"
    assert disk("locate", d)["entry"]["file"] == "main/第二章/章节二/小节.md"
    external = home / "书 #1"
    (external / "章").mkdir(parents=True)
    (external / "章.md").write_bytes(b"[section](./section.md)")
    (external / "章/未登记.md").write_bytes(b"ignored")
    (external / "assets").mkdir()
    (external / "assets/ignore.md").write_bytes(b"ignored")
    album = disk("create", "书", "--text", "前言")["file"]
    disk("mount", c, external, code=4)
    disk("mount", b, external, code=4)
    disk("mount", album, external / "章.md", code=4)
    album = disk("mount", album, external)["file"]
    assert disk("read", album)["markdown"] == "前言"
    atlas, chapter, existing_child = disk("list", "--root", album)["items"]
    assert existing_child["parent"] == chapter["file"] and existing_child["title"] == "未登记"
    section = disk("create", "节", "--parent", chapter["file"], "--text", "section")["entry"]
    assert chapter["owner"] == album and section["parent"] == chapter["file"]
    disk("append", section["file"], "--text", "!")
    assert (external / "章/节.md").read_bytes() == b"section!"
    note = disk("create", "新页", "--owner", album)["file"]
    assert (external / "新页.md").exists() and not (external / "sub").exists()
    (external / "资料").mkdir()
    (external / "资料/补遗.md").write_bytes(b"more")
    disk("locate", "--path", external / "资料/补遗.md", code=3)
    disk("locate", "--path", external / "资料.md", code=3)
    assert not (book / "sub/书").exists()
    disk("rename", chapter["file"], "改名")
    assert Path(disk("read", "--path", external / "改名/节.md")["file"]) == external / "改名/节.md"
    refs = [json.loads(p.read_bytes()) for p in records(book, "mount")]
    assert len([ref for ref in refs if "mount" in ref]) == 1
    assert (external / "README.md").read_text(encoding="utf8") == "前言"
    meta = external / "assets/guidance/README.md.json"
    original = meta.read_bytes()
    atlas = json.loads(original)
    assert atlas == {"version": version, "title":"书"}
    assert note == (external / "新页.md").as_posix()
    assert list(meta.parent.glob("*.json")) == [meta]
    if sys.platform.startswith("linux"):
        # QLockFile owned by this still-running process, outside the workspace.
        key = hashlib.sha256(str(Path(note).resolve()).encode()).hexdigest()
        lock = home / "cache/Guidance/locks" / (key + ".lock")
        with lock.open("x") as guard:
            guard.write(f"{os.getpid()}\n{Path('/proc/self/exe').resolve().name}\n{os.uname().nodename}\n")
        try:
            before = index_path.read_bytes()
            disk("rename", note, "占用中", code=4)
            disk("unmount", album, code=4)
            assert index_path.read_bytes() == before and meta.read_bytes() == original
            assert (external / "新页.md").exists() and not (external / "占用中.md").exists()
        finally:
            lock.unlink()
    atlas["private"] = True
    meta.write_text(json.dumps(atlas), encoding="utf8")
    run("read", "--standalone", external / "新页.md", code=3)
    disk("read", note, code=3)
    meta.write_bytes(original)
    disk("unmount", album)
    assert (external / "改名/节.md").exists() and meta.read_bytes() == original
    disk("read", note, code=3)
    disk("read", album, code=3)
    assert disk("create", "书", "--mount", external)["file"] == album
    assert disk("read", note)["entry"]["owner"] == album
    disk("unmount", album)
    folder = disk("create", "资料", "--mount", home / "目录", "--mkdir")["file"]
    disk("write", folder, "--text", "x")
    disk("unmount", folder)
    assert (home / "目录").is_dir()
    project = home / "现有目录"
    project.mkdir()
    (project / "README.md").write_bytes(b"home")
    (project / "note.md").write_bytes(b"note")
    linked = disk("create", "项目", "--parent", b, "--mount", project)["file"]
    assert disk("read", linked)["markdown"] == "home"
    assert disk("locate", "--path", project / "note.md")["entry"]["path"] == ["第二章", "项目", "note"]
    disk("unmount", linked)
    album = disk("create", "移动测试")["file"]
    child_atlas = disk("create", "独立子图鉴", "--parent", album)["file"]
    child_file = Path(disk("locate", child_atlas)["absolutePath"])
    chapter = disk("create", "章节", "--owner", album)["file"]
    section = disk("create", "小节", "--parent", chapter)["file"]
    source = book / "main/移动测试"
    (source / "assets").mkdir(exist_ok=True)
    (source / "assets/a.png").write_bytes(b"\0picture")
    (source / "assets/same.png").write_bytes(b"identical")
    (source / ".hidden").write_bytes(b"unindexed")
    (source / "自动发现.md").write_bytes(b"source")
    discovered = disk("locate", "--path", source / "自动发现.md")["file"]
    raw = b"\xef\xbb\xbf![pic](assets/a.png)\r\n[section](./%E7%AB%A0%E8%8A%82.md)\r\n"
    (source / "README.md").write_bytes(raw)
    dest = home / "新位置 #2"
    dest.mkdir(parents=True)
    (dest / ".hidden").write_bytes(b"keep")
    (dest / "自动发现.md").write_bytes(b"target")
    before = index_path.read_bytes()
    disk("restore-folder", album, code=4)
    disk("move-folder", section, dest, code=4)
    disk("move-folder", album, source / "assets", code=4)
    disk("move-folder", album, book, code=4)
    assert index_path.read_bytes() == before and (dest / ".hidden").read_bytes() == b"keep"
    (dest / "assets").mkdir()
    (dest / "assets/a.png").write_bytes(b"original")
    (dest / "assets/a-2.png").write_bytes(b"taken")
    (dest / "assets/same.png").write_bytes(b"identical")
    (source / "参考.md").write_bytes(b"[id]: assets/a.png#id\n`![skip](assets/a.png)`\n"
                                   b'<img src="assets/a.png">\n![img](assets/a.png?q=1#p)\n')
    (dest / "README.md").write_bytes(raw)
    (dest / "index.md").write_text("[old](README.md#here) ![pic](assets/a.png)",encoding="utf8")
    (dest / "章节.md").write_bytes(b"existing")
    (dest / "章节-2.md").write_bytes(b"taken")
    (dest / "章节").mkdir()
    (dest / "章节/小节.md").write_bytes(b"untracked")
    result = disk("move-folder", album, dest)
    assert Path(result["directory"]) == dest
    album = result["file"]
    chapter = (dest / "章节-3.md").as_posix()
    section = (dest / "章节-3/小节.md").as_posix()
    discovered = (dest / "自动发现-2.md").as_posix()
    assert not source.exists() and (dest / "README-2.md").read_bytes() == raw
    assert (dest / "README.md").read_bytes().startswith(b"\xef\xbb\xbf![pic](assets/a-3.png)\r\n")
    assert (dest / "assets/a.png").read_bytes() == b"original"
    assert (dest / "assets/a-3.png").read_bytes() == b"\0picture"
    assert (dest / "assets/same.png").read_bytes() == b"identical" and not (dest / "assets/same-2.png").exists()
    assert (dest / "参考.md").read_bytes() == (b"[id]: assets/a-3.png#id\n`![skip](assets/a.png)`\n"
                                            b'<img src="assets/a-3.png">\n![img](assets/a-3.png?q=1#p)\n')
    assert (dest / ".hidden").read_bytes() == b"keep"
    assert (dest / ".hidden-2").read_bytes() == b"unindexed"
    assert disk("read", discovered)["markdown"] == "source"
    assert disk("read", "--path", dest / "自动发现.md")["markdown"] == "target"
    assert (dest / "index.md").read_text(encoding="utf8") == "[old](README-2.md#here) ![pic](assets/a.png)"
    assert Path(disk("locate", chapter)["absolutePath"]) == dest / "章节-3.md"
    assert Path(disk("locate", section)["absolutePath"]) == dest / "章节-3/小节.md"
    assert (dest / "章节/小节.md").read_bytes() == b"untracked"
    assert Path(disk("links", album)["items"][1]["target"]) == dest / "章节-3.md"
    assert Path(disk("locate", child_atlas)["absolutePath"]) == child_file
    disk("append", section, "--text", "moved")
    result = disk("restore-folder", album)
    assert Path(result["directory"]) == source
    album = result["file"]
    section = "main/移动测试/章节-3/小节.md"
    assert not dest.exists() and (source / "assets/a-3.png").read_bytes() == b"\0picture"
    assert (source / "README-2.md").read_bytes() == raw
    assert not disk("check", "--root", album)["items"]
    assert disk("read", section)["markdown"] == "moved"
    assert disk("locate", child_atlas)["entry"]["parent"] == album
    disk("delete", album, "--recursive")
    third = book / "main/第二章/外部.md"
    third.write_bytes(b"external")
    assert disk("read", "--path", third)["markdown"] == "external"
    third.unlink()
    test_companions(run, disk, home, version)
    test_partial_sync(run, home)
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
        assert Path(live("status")["file"]) == Path(found["absolutePath"])
        assert any(item["name"] == "加粗" for item in live("actions")["actions"])
        assert live("select", "--start", "0", "--end", "2")["selection"] == "题目"
        live("action", "全选")
        assert "象征" in live("read")["selection"]
        live("action", "不存在", code=3)
        live("select", "--start", "0")
        live("select", "--start", "999999", code=2)
        assert not list(book.rglob("*.lock"))
        if sys.platform.startswith("linux"):
            assert list((home / "cache" / "Guidance" / "locks").glob("*.lock"))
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
        (home / "独立.md.html").write_bytes(b"invalid legacy style")
        damaged = launch(home / "独立.md")
        status = run("read", "--window", damaged)
        assert status["warning"] and status["htmlStatus"] == "disabled" and not status["autoSave"]
    finally:
        for proc in processes:
            proc.terminate()
            proc.wait(timeout=5)


def test_partial_sync(run, home):
    first, second = home / "设备甲", home / "设备乙"

    def files(directory):
        return {p.relative_to(directory): p.read_bytes() for p in directory.rglob("*") if p.is_file()}

    run("init", "--notebook", first)
    shelf = run("create", "课程", "--notebook", first, "--text", "课程\r\n")["file"]
    before = files(first)
    assert set(before) == {Path("notebook.json"), Path(shelf)}
    shutil.copytree(first, second)
    for device, title in ((first, "甲"), (second, "乙")):
        run("create", title, "--notebook", device, "--owner", shelf, "--private", "--secret", "--text", title)
        after = files(device)
        assert all(after[p] == data for p, data in before.items())
        assert after.keys() - before.keys() == {
            Path(f"main/课程/{title}.md"), Path(f"main/课程/assets/guidance/{title}.md.json")}
    for source, target in ((first, second), (second, first)):
        incoming = files(source).keys() - files(target).keys()
        for rel in sorted(incoming, key=lambda p: p.suffix != ".json"):
            shutil.copy2(source / rel, target / rel)
            if rel.suffix == ".json":
                partial = files(target)
                # An incoming private record reserves its path but does not
                # prevent another document in the same atlas from being saved.
                run("create", rel.name.removesuffix(".md.json"), "--owner", shelf, "--notebook", target, code=4)
                assert files(target) == partial
                unrelated = run("create", "同步中", "--owner", shelf, "--notebook", target)["file"]
                assert files(target) == {**partial, Path(unrelated): b""}
                run("delete", unrelated, "--notebook", target)
                assert files(target) == partial
    assert files(first) == files(second)
    for device in (first, second):
        assert len(run("list", "--notebook", device, "--private")["items"]) == 3
        assert len(run("list", "--notebook", device)["items"]) == 1

    # Two independent mounts, including order-only metadata with no body.
    # Saving a structural change elsewhere must leave the exact bytes alone.
    offline, active = home / "部分同步", home / "正在编辑"
    offline.mkdir()
    active.mkdir()
    for folder in (offline, active):
        run("create", folder.name, "--mount", folder, "--notebook", first)
    meta = offline / "assets/guidance"
    meta.mkdir(parents=True, exist_ok=True)
    orphan = meta / "waiting.md.json"
    version = json.loads((first / "notebook.json").read_bytes())["version"]
    orphan.write_bytes((json.dumps({"order": "ab8", "version": version}) + "\r\n").encode())
    original = files(offline)
    stamp = orphan.stat().st_mtime_ns
    entry = run("create", "新页", "--owner", active / "README.md", "--notebook", first,
                "--text", "hello\r\n")["file"]
    run("rename", entry, "重命名", "--notebook", first)
    assert (active / "重命名.md").read_bytes() == b"hello\r\n"
    run("restore-folder", offline / "README.md", "--notebook", first, code=4)
    assert files(offline) == original and orphan.stat().st_mtime_ns == stamp
    run("unmount", offline / "README.md", "--notebook", first)
    assert files(offline) == original


def test_companions(run, disk, home, version):
    entry = disk("create", "带排版", "--text", "你好")["file"]
    file = Path(disk("locate", entry)["absolutePath"])
    html = Path(str(file) + ".html")
    raw = "<html><body><b>你好</b></body></html>\n<!--Guidance:W10=-->"
    disk("write", entry, "--html", "--text", raw)
    info = disk("read", entry)
    assert info["markdown"] == "**你好**" and not html.exists() and not info["hasHtml"]
    original = f'<!-- Guidance file version="{version}" sha256="{info["revision"]}" -->\n' + raw
    html.write_bytes(original.encode())
    info = disk("read", entry)
    assert info["warning"] and disk("read", "--path", html)["html"] == original
    html.write_bytes(original.replace(version, "20990101", 1).encode())
    assert disk("read", entry)["htmlStatus"] == "valid"
    disk("write", entry, "--html", "--text", raw, "--if-match", info["htmlRevision"], code=4)
    temp = home / "排版.html"
    temp.write_bytes(original.replace("你好", "再见").encode())
    disk("write", entry, "--text", "不匹配", "--html-input", temp, "--if-match", info["revision"], code=4)
    disk("write", entry, "--text", "再见", "--html-input", temp, "--if-match", info["revision"])
    assert not html.exists() and file.read_bytes() == "**再见**".encode()
    external = home / "独立.md"
    external.write_bytes("你好".encode())
    run("write", "--standalone", external, "--html", "--text", raw)
    assert external.read_bytes() == "**你好**".encode() and not Path(str(external)+".html").exists()
    html.write_bytes((f'<!-- Guidance file version="{version}" sha256="{hashlib.sha256(file.read_bytes()).hexdigest()}" -->\n' +
                      raw.replace("W10=", "!!!!")).encode())
    damaged = html.read_bytes()
    report = disk("read", entry)
    assert report["warning"] and not report["autoSave"] and report["htmlStatus"] == "disabled"
    disk("append", entry, "--text", "错误", code=4)
    disk("read", entry, "--html", code=4)
    assert html.read_bytes() == damaged and file.read_bytes() == "**再见**".encode()
    html.unlink()
    disk("delete", entry)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        test(str(Path(sys.argv[1]).resolve()), Path(temp))
