"""Read-only structural checks for a Guidance format-5 library (Python 3.10+)."""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import re
from urllib.parse import unquote, urlsplit

LIMIT = 64 << 20
# Mirror the code exclusions and image prefix conversion in MdStore::imageLinks.
IMAGES = re.compile(
    r"(?m)^[ \t]*(`{3,}|~{3,})[^\n]*\n[\s\S]*?(?:^[ \t]*\1[ \t]*(?:\n|\Z)|\Z)"
    r"|(`+)[^\n]*?\2|(!\[[^\]\n]*\]\(<?)(\.\./)?"
    r"(assets/(?:[^<>()\n]|\([^()\n]*\))+?)(?:>?(?:[ \t]+[\"'][^\"'\n]*[\"'])?\))"
)
LINK = re.compile(r"\]\(\s*<?(file:///+(?:[^\s<>()]|\([^()\s]*\))+)>?(?=\s|\))", re.I)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def redirected(path):
    return path.is_symlink() or getattr(path, "is_junction", lambda: False)()


def read(path):
    require(not redirected(path) and path.is_file(), "缺少普通文件或路径为链接")
    require(path.stat().st_size <= LIMIT, "文件超过 64 MiB")
    return path.read_bytes()


def index(root):
    doc = json.loads(read(root / "diary.json").decode("utf-8-sig"))
    require(isinstance(doc, dict) and doc.get("format") == 5, "仅支持 format 5")
    rows = doc.get("items")
    require(isinstance(rows, list) and len(rows) <= 100000, "items 类型或数量错误")
    items, paths = {}, set()
    for n, row in enumerate(rows):
        require(isinstance(row, dict), f"items[{n}] 不是对象")
        for key in ("id", "title", "file", "kind", "parent", "owner"):
            require(isinstance(row.get(key, ""), str), f"items[{n}].{key} 不是字符串")
        uid, name = row.get("id"), row.get("file", "")
        require(uid and uid not in items and "title" in row, f"items[{n}] ID 重复或缺少字段")
        require(row.get("kind") in ("first", "second"), f"{uid} 类型无效")
        require(re.fullmatch(r"entries/(?!\.)[^/\\:\x00]+\.md", name), f"{uid} 路径无效")
        require(name.casefold() not in paths, f"{uid} 文件路径冲突")
        paths.add(name.casefold())
        items[uid] = row
    for uid, row in items.items():
        owner = row.get("owner", "")
        if row["kind"] == "first":
            require(not owner, f"{uid} 一级词条含 owner")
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


def internal_body(text):
    text = text.replace("\r\n", "\n").replace("\r", "\n")
    def convert(match):
        if not match[4]:
            return match[0]
        start = match.start(4) - match.start()
        return match[0][:start] + match[0][start + 3:]
    return IMAGES.sub(convert, text)


def cache_status(path, body):
    if not path.exists() and not redirected(path):
        return "none"
    raw = read(path)
    digest = hashlib.sha256(body.encode("utf-8")).hexdigest()
    require(raw.startswith(f"<!-- {digest} -->\n".encode()), "排版缓存签名不匹配")
    rich = raw.decode("utf-8")
    _, marker, trailer = rich.rpartition("\n<!--Guidance:")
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
    if (root / "notebook.lock").exists():
        print("提示：发现 notebook.lock，索引可能正在更新。")
    try:
        items = index(root)
        selected = list(dict.fromkeys(args.id)) if args.id else list(items)
        require(all(uid in items for uid in selected), "指定的 ID 不在索引中")
        for path in (root / "entries", root / "entries" / ".rich"):
            require(not redirected(path), "条目目录为链接或联接，跳过读取")
    except (OSError, ValueError) as exc:
        print(f"索引检查失败：{exc}")
        return 2
    errors = 0
    for uid in selected:
        path = root / items[uid]["file"]
        try:
            body = internal_body(read(path).decode("utf-8-sig"))
            status = cache_status(path.parent / ".rich" / (path.stem + ".html"), body)
            summary = f"{uid} cache={status}"
            if path.with_name(path.name + ".guidance.lock").exists():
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
