"""Read-only structural checks for a Guidance notebook (Python 3.10+)."""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import sys
from urllib.parse import unquote, urlsplit

LIMIT = 64 << 20
LINK = re.compile(r"\]\(\s*<?(file:///+(?:[^\s<>()]|\([^()\s]*\))+)>?(?=\s|\))", re.I)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def supported_document(name):
    # Keep in sync with MdStore::documentFilters, including mounted TXT entries.
    path = Path(name)
    return path.name.casefold() == "readme" or path.suffix.casefold() in {
        ".md", ".markdown", ".mdown", ".mkd", ".mkdn", ".mdwn", ".txt", ".text", ".log"
    }


def redirected(path):
    return path.is_symlink() or getattr(path, "is_junction", lambda: False)()


def read(path):
    require(not redirected(path) and path.is_file(), "缺少普通文件或路径为链接")
    require(path.stat().st_size <= LIMIT, "文件超过 64 MiB")
    return path.read_bytes()


def mount_root(root, link):
    uri = urlsplit(link)
    require(uri.scheme in ("", "file") and not uri.netloc, "挂载路径无效")
    path = unquote(uri.path)
    if os.name == "nt" and re.match(r"^/[A-Za-z]:/", path):
        path = path[1:]
    target = Path(os.path.abspath(root / path))
    require(target.is_dir() and not any(redirected(p) for p in [target, *target.parents]),
            "挂载目录缺失或为链接")
    return target


def index(root):
    root = root.absolute()
    marker = json.loads(read(root / "notebook.json").decode("utf-8-sig"))
    require(marker == {"version": "20261221", "layout": "paths"}, "目录格式不符，请按 MIGRATE.md 迁移副本")
    items, paths, parents = {}, set(), {}

    def metadata(base):
        folder = base / "assets/guidance"
        require(not redirected(folder.parent) and not redirected(folder), "元数据目录为链接")
        if not folder.exists():
            return
        require(folder.is_dir(), f"元数据目录无效 {folder}")
        for current, dirs, files in os.walk(folder):
            for name in dirs:
                require(not redirected(Path(current) / name), "元数据子目录为链接")
            for name in files:
                path = Path(current) / name
                require(name.endswith(".json"), f"不明元数据文件 {path}")
                record = json.loads(read(path).decode("utf-8-sig"))
                require(isinstance(record, dict) and record.pop("version", None) == marker["version"],
                        f"元数据版本不符 {path}")
                yield path.relative_to(folder).as_posix()[:-5], record

    main = root / "main"
    require(not redirected(main), "main 是链接")
    roots = []
    for folder in main.iterdir():
        if not folder.is_dir() or redirected(folder):
            continue
        require(not (folder / "atlas.json").exists(), f"旧索引仍位于 {folder}")
        if (folder / "README.md").exists() or any(metadata(folder)):
            roots.append((folder, None))
    for name, record in metadata(root):
        require(name.endswith(".mount") and set(record) <= {"mount", "parent"} and record.get("mount"),
                f"挂载记录无效 {name}")
        roots.append((mount_root(root, record["mount"]), record.get("parent", "")))

    for base, parent in roots:
        require(not (base / "atlas.json").exists(), f"发现旧图鉴索引 {base}")
        overrides = dict(metadata(base))
        for rel, attrs in overrides.items():
            allowed = {"title", "readOnly", "private", "implicit"}
            allowed.add("parent" if rel == "README.md" else "order")
            require(set(attrs) <= allowed and supported_document(rel), f"不明属性或路径 {rel}")
            require(all(not part.startswith(".") and part.casefold() != "assets" for part in Path(rel).parts),
                    f"非法路径 {rel}")
            require(all(isinstance(attrs.get(flag, False), bool) for flag in ("private", "readOnly", "implicit")),
                    f"保护属性错误 {rel}")
        home = base / "README.md"
        require(home.is_file(), f"缺少图鉴首页 {home}")
        if parent is None:
            parent = overrides.get("README.md", {}).get("parent", "")
        parents[home] = Path(os.path.abspath(root / parent)) if parent else None
        pending = [base]
        for rel, attrs in list(overrides.items()):
            candidate = base / rel
            require(not any(redirected(p) for p in (candidate, *candidate.parents)), "元数据目标不能是链接")
            if attrs.get("implicit") and not candidate.exists() and candidate.with_suffix("").is_dir():
                pending.append(candidate.with_suffix(""))
            elif candidate.exists() and rel != "README.md":
                pending.append(candidate.parent)
        visited = set()
        for directory in pending:
            if directory in visited:
                continue
            visited.add(directory)
            require(not redirected(directory), f"词条目录为链接 {directory}")
            for file in directory.iterdir():
                if not file.is_file() or not supported_document(file.name) or file.name.startswith("."):
                    continue
                require(not redirected(file), f"词条为链接 {file}")
                rel = file.relative_to(base).as_posix()
                entry = overrides.pop(rel, {})
                location = file.relative_to(root).as_posix() if base.parent == main else file.as_posix()
                require(location.casefold() not in paths, f"路径重复 {location}")
                paths.add(location.casefold())
                items[location] = dict(entry, base=base, file=rel)
                child = file.with_suffix("") if file.suffix.lower() == ".md" else file
                if file != home and child.is_dir():
                    pending.append(child)
        for rel, attrs in overrides.items():
            require(attrs.get("implicit") and (base / rel).with_suffix("").is_dir(),
                    f"存在元数据但找不到正文 {base / rel}")
    for home in parents:
        current, seen = home, set()
        while current:
            require(current in parents and current not in seen and len(seen) < 64,
                    f"父图鉴缺失、循环或过深 {home}")
            seen.add(current)
            current = parents[current]
    return items


def lock_path(path):
    target = path.resolve().as_posix()
    if os.name == "nt":
        root = Path(os.environ["LOCALAPPDATA"]) / "Guidance" / "cache"
        target = target.casefold()
    elif sys.platform == "darwin":
        root = Path.home() / "Library/Caches/Guidance"
    else:
        root = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "Guidance"
    return root / "locks" / (hashlib.sha256(target.encode()).hexdigest() + ".lock")


def cache_status(path, body):
    if not path.exists() and not redirected(path):
        return "none"
    raw = read(path)
    digest = hashlib.sha256(body).hexdigest()
    header = re.match(rb'<!-- Guidance file version="[0-9]+" sha256="([0-9a-f]{64})" -->\n', raw)
    require(header and header[1].decode() == digest, "排版文件头或正文签名无效")
    rich = raw.decode("utf-8")
    page, marker, trailer = rich.rpartition("\n<!--Guidance:")
    require("<body" in page.lower() and page.lower().strip().endswith("</body></html>"), "排版 HTML 不完整")
    require(marker and trailer.endswith("-->"), "缺少排版元数据尾注")
    blocks = json.loads(base64.b64decode(trailer[:-3], validate=True).decode("utf-8"))
    require(isinstance(blocks, list) and all(isinstance(x, dict) for x in blocks),
            "排版元数据应为对象数组")
    return "valid"


def local_links(body):
    checked = missing = skipped = 0
    for match in LINK.finditer(body):
        url = urlsplit(match[1])
        path = unquote(url.path)
        windows = re.match(r"^/[A-Za-z]:/", path)
        if url.netloc or path.startswith("//") or "\\" in path or (windows and os.name != "nt"):
            skipped += 1
            continue
        if windows:
            path = path[1:]
        if os.name == "nt" and not windows:
            skipped += 1
            continue
        checked += 1
        if not Path(path).exists():
            missing += 1
    return checked, missing, skipped


def main():
    parser = argparse.ArgumentParser(description="只读检查 Guidance 词库，不启动软件。")
    parser.add_argument("root", type=Path)
    parser.add_argument("--path", action="append", help="只检查指定路径，可多次指定")
    parser.add_argument("--links", action="store_true", help="检查常见本机 file:/// 行内链接")
    args = parser.parse_args()
    root = args.root
    if lock_path(root / "notebook.json").exists():
        print("提示：发现索引锁，索引可能正在更新。")
    try:
        items = index(root)
        selected = list(dict.fromkeys(args.path)) if args.path else list(items)
        require(all(entry_path in items for entry_path in selected), "指定的正文路径不存在")
    except (OSError, ValueError) as exc:
        print(f"索引检查失败：{exc}")
        return 2
    errors = 0
    for entry_path in selected:
        try:
            row = items[entry_path]
            base = row["base"]
            path = base / row["file"]
            parent = path.parent
            while parent != base:
                require(not redirected(parent), "条目目录为链接或联接")
                parent = parent.parent
            if row.get("implicit") and not path.exists() and path.with_suffix("").is_dir():
                print(f"{entry_path} implicit")
                continue
            raw = read(path)
            body = raw.decode("utf-8-sig")
            status = cache_status(path.with_name(path.name + ".html"), raw)
            summary = f"{entry_path} legacy_html={status}"
            if lock_path(path).exists():
                summary += " write-lock"
            if args.links:
                checked, missing, skipped = local_links(body)
                summary += f" checked={checked} missing={missing} skipped={skipped}"
                errors += int(missing > 0)
            print(summary)
        except (OSError, ValueError) as exc:
            errors += 1
            print(f"{entry_path} 检查失败：{exc}")
    print(f"索引 {len(items)} 项，检查正文 {len(selected)} 项，异常 {errors} 项。")
    return int(errors > 0)


if __name__ == "__main__":
    raise SystemExit(main())
