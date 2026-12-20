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
    doc = json.loads(read(root / "notebook.json").decode("utf-8-sig"))
    require(isinstance(doc, dict) and isinstance(doc.get("version"), str)
            and re.fullmatch("[0-9]+", doc["version"]), "笔记本版本字段无效")
    refs = doc.get("atlases")
    require(isinstance(refs, list) and len(refs) <= 100000, "缺少 atlases，请先按 MIGRATE.md 手动迁移")
    rows, items, paths = [], {}, set()
    for ref in refs:
        require(isinstance(ref, dict) and ("directory" in ref) != ("mount" in ref), "图鉴引用无效")
        if "mount" in ref:
            require(isinstance(ref["mount"], str) and ref["mount"], "挂载路径无效")
            base = mount_root(root, ref["mount"])
        else:
            name = ref["directory"]
            require(isinstance(name, str) and re.fullmatch(r"main/[^./\\:][^/\\:]*", name), "图鉴目录无效")
            base = root / name
            require(not redirected(base) and not redirected(base.parent), "图鉴目录为链接")
        data = json.loads(read(base / "atlas.json").decode("utf-8-sig"))
        require(isinstance(data, dict) and isinstance(data.get("items"), list)
                and isinstance(data.get("version"), str) and data["version"].isdigit(), "图鉴元数据无效")
        require(not {"mount", "owner", "parent"}.intersection(data), "图鉴属性不应包含日记本引用")
        entries = data.pop("items")
        rows.append(dict(data, kind="first", parent=ref.get("parent", ""), file="README.md", base=base))
        known = {"readme.md"}
        for row in entries:
            require(isinstance(row, dict) and isinstance(row.get("file"), str)
                    and not {"kind", "owner", "mount"}.intersection(row), "词条记录无效")
            name = row["file"]
            require(name.casefold() not in known and supported_document(name)
                    and all(part and not part.startswith(".") and part.lower() != "assets"
                            and not re.search(r"[\\:\x00]", part) for part in name.split("/")),
                    "词条路径无效或重复")
            known.add(name.casefold())
            target = base / name
            for parent in Path(name).parents:
                require(not redirected(base / parent), "词条目录为链接或联接")
            require(not redirected(target), "词条文件为链接或联接")
            if target.exists():
                rows.append(dict(row, kind="second", owner=data.get("id"), base=base))
            elif target.with_suffix("").is_dir():
                rows.append(dict(row, kind="second", owner=data.get("id"), base=base, implicit=True))
        for file in base.iterdir():
            if (not supported_document(file.name) or file.name.startswith(".") or redirected(file)
                    or not file.is_file() or file.name.casefold() in known):
                continue
            key = hashlib.sha256(f"{data.get('id')}/{file.name}".encode()).hexdigest()[:32]
            rows.append(dict(kind="second", owner=data.get("id"), base=base, id=key,
                             title=file.stem, file=file.name))
        require(len(rows) <= 100000, "词条过多")
    for n, row in enumerate(rows):
        require(isinstance(row, dict), f"items[{n}] 不是对象")
        for key in ("id", "title", "file", "kind", "parent", "owner"):
            require(isinstance(row.get(key, ""), str), f"items[{n}].{key} 不是字符串")
        uid, name = row.get("id"), row.get("file", "")
        require(uid and uid not in items and "title" in row, f"items[{n}] ID 重复或缺少字段")
        require(row.get("kind") in ("first", "second"), f"{uid} 类型无效")
        base = row["base"]
        require(supported_document(name)
                and all(part and not part.startswith(".") and part.lower() != "assets"
                        and not re.search(r"[\\:\x00]", part) for part in name.split("/")),
                f"{uid} 路径无效")
        require(isinstance(row.get("readOnly", False), bool) and isinstance(row.get("mount", ""), str),
                f"{uid} 只读或链接字段无效")
        key = str(base / name).casefold()
        require(key not in paths, f"{uid} 文件路径冲突")
        paths.add(key)
        items[uid] = row
    for uid, row in items.items():
        owner = row.get("owner", "")
        if row["kind"] == "first":
            require(not owner, f"{uid} 图鉴含 owner")
        else:
            require(items.get(owner, {}).get("kind") == "first", f"{uid} owner 无效")
        seen = {uid}
        parent = row.get("parent")
        while parent:
            require(parent not in seen and len(seen) < 64, f"{uid} 父链循环或过深")
            other = items.get(parent)
            require(other and other["kind"] == row["kind"] and other.get("owner", "") == owner,
                    f"{uid} 父项缺失、类型或归属不符")
            seen.add(parent)
            parent = other.get("parent")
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
    parser.add_argument("--id", action="append", help="只检查指定 ID 的正文，可多次指定")
    parser.add_argument("--links", action="store_true", help="检查常见本机 file:/// 行内链接")
    args = parser.parse_args()
    root = args.root
    if lock_path(root / "notebook.json").exists():
        print("提示：发现索引锁，索引可能正在更新。")
    try:
        items = index(root)
        selected = list(dict.fromkeys(args.id)) if args.id else list(items)
        require(all(uid in items for uid in selected), "指定的 ID 不在索引中")
    except (OSError, ValueError) as exc:
        print(f"索引检查失败：{exc}")
        return 2
    errors = 0
    for uid in selected:
        try:
            row = items[uid]
            base = row["base"]
            path = base / row["file"]
            parent = path.parent
            while parent != base:
                require(not redirected(parent), "条目目录为链接或联接")
                parent = parent.parent
            if row.get("implicit") and not path.exists() and path.with_suffix("").is_dir():
                print(f"{uid} implicit")
                continue
            raw = read(path)
            body = raw.decode("utf-8-sig")
            status = cache_status(path.with_name(path.name + ".html"), raw)
            summary = f"{uid} legacy_html={status}"
            if lock_path(path).exists():
                summary += " write-lock"
            if args.links:
                checked, missing, skipped = local_links(body)
                summary += f" checked={checked} missing={missing} skipped={skipped}"
                errors += int(missing > 0)
            print(summary)
        except (OSError, ValueError) as exc:
            errors += 1
            print(f"{uid} 检查失败：{exc}")
    print(f"索引 {len(items)} 项，检查正文 {len(selected)} 项，异常 {errors} 项。")
    return int(errors > 0)


if __name__ == "__main__":
    raise SystemExit(main())
