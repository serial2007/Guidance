"""Validate generated Guidance chapter notes. Read only; no GUI."""
import argparse
from functools import lru_cache
import os
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote, urlsplit

from PIL import Image

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "guidance/scripts"))
from check_library import index


@lru_cache(maxsize=None)
def page_count(path):
    info = subprocess.check_output(["pdfinfo", str(path)], env={**os.environ, "LC_ALL": "C"})
    match = re.search(rb"^Pages:\s+(\d+)", info, re.M)
    if not match:
        raise ValueError(f"无法读取页数：{path.name}")
    return int(match[1])


def check(root, source, entry):
    title = entry.get("title", Path(entry["file"]).stem)
    if title.endswith("要点") or Path(entry["file"]).stem.endswith("要点"):
        raise ValueError("章名含多余后缀")
    note = root / entry["file"]
    relative = Path(entry["file"])
    if (not relative.parts or relative.is_absolute()
            or ".." in relative.parts or note.is_symlink()
            or any((root / folder).is_symlink() for folder in relative.parents)
            or not note.resolve().is_relative_to(root.resolve())):
        raise ValueError("非正常词条路径")
    text = note.read_text(encoding="utf-8-sig")
    links = images = 0
    for section in re.split(r"(?m)(?=^## )", text):
        if not section.strip():
            continue
        has_source = False
        caption = None
        for img, label, href in re.findall(r"(!?)\[([^\]\n]*)\]\(([^()\n]+)\)", section):
            url = urlsplit(href)
            pdf = not img and url.path.lower().endswith(".pdf")
            if caption is not None and (not pdf or not label.startswith(caption + " · ")):
                raise ValueError(f"插图缺少对应的页码链接：{caption}（下一链接文字须以“{caption} · ”开头）")
            if not img and not pdf:
                continue
            path = Path(unquote(url.path))
            if url.scheme or url.netloc or path.is_absolute():
                raise ValueError(f"不是相对链接：{href}")
            if img:
                size = re.fullmatch(r"(.+)(?:\||;size=)([1-9]\d{0,4})x([1-9]\d{0,4})", label)
                if not size:
                    raise ValueError(f"缺少有效显示尺寸：{label}")
                asset = note.parent / path
                if (path.parent != Path("assets") or asset.is_symlink()
                        or asset.parent.is_symlink() or not size[1].strip()):
                    raise ValueError(f"图片路径或图名无效：{href}")
                with Image.open(asset) as image:
                    image.load()
                caption = size[1]
                images += 1
            else:
                page = re.fullmatch(r"page=([1-9]\d*)", url.fragment)
                total = page_count((source / relative.parent / path).resolve(strict=True))
                if not page or int(page[1]) > total:
                    raise ValueError(f"页码无效：{href}")
                shown = re.search(r"第\s*(\d+)(?:[–—至-](\d+))?\s*页", label)
                if not shown or shown[1] != page[1]:
                    raise ValueError(f"显示页码与链接不一致：{label}")
                if shown[2] and not int(page[1]) <= int(shown[2]) <= total:
                    raise ValueError(f"显示页码范围无效：{label}")
                if caption is None:
                    has_source = True
                elif shown[2]:
                    raise ValueError(f"插图应链接到单页：{caption}")
                caption = None
                links += 1
        if caption is not None:
            raise ValueError(f"插图缺少对应的页码链接：{caption}（下一链接文字须以“{caption} · ”开头）")
        if section.startswith("## ") and not has_source:
            raise ValueError(f"缺少页码：{section.splitlines()[0]}")
    if not links or not images:
        raise ValueError("缺少课件链接或插图")
    return links, images


def course_entries(root, ids):
    entries = {}
    for uid in ids:
        relative = Path(uid)
        if relative.is_absolute():
            try:
                relative = relative.resolve().relative_to(root)
            except ValueError:
                raise ValueError(f"不在课程目录内：{uid}") from None
        if not relative.suffix:
            candidate = relative.with_suffix(".md")
            if (root / candidate).is_file():
                relative = candidate
        entries[uid] = {"title": relative.stem, "base": root, "file": relative.as_posix()}
    return entries


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, help="日记本根目录，或直接给出课程目录（含 README.md）")
    parser.add_argument("ids", nargs="+", help="索引中的正文路径/ID，或课程目录下的章节文件名")
    parser.add_argument("--source-root", type=Path)
    args = parser.parse_args()
    root = args.root.resolve()
    if (root / "notebook.json").is_file():
        entries = index(root)
        sources = index(args.source_root.resolve()) if args.source_root else entries
        source_for = lambda uid: sources[uid]["base"]
    elif (root / "README.md").is_file():
        source_base = args.source_root.resolve() if args.source_root else root
        try:
            entries = course_entries(root, args.ids)
        except ValueError as error:
            raise SystemExit(str(error)) from error
        source_for = lambda uid: source_base
    else:
        raise SystemExit(f"{root}: 缺少 notebook.json 或课程目录 README.md")
    totals = [0, 0]
    for uid in args.ids:
        try:
            entry = entries[uid]
            counts = check(entry["base"], source_for(uid), entry)
        except (KeyError, OSError, ValueError, subprocess.CalledProcessError) as error:
            raise SystemExit(f"{uid}: {error}") from error
        totals = [a + b for a, b in zip(totals, counts)]
    print(f"{len(args.ids)} 章，{totals[0]} 个页码链接，{totals[1]} 处插图。")


if __name__ == "__main__":
    main()
