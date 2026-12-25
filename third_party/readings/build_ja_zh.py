"""Build ja-zh.z from Japanese-Chinese-thesaurus final.json and zh-ja-dict.

Usage: python3 third_party/readings/build_ja_zh.py <final.json> <glosses.jsonl>
Download source files from:
https://raw.githubusercontent.com/lxl66566/Japanese-Chinese-thesaurus/main/final.json
https://raw.githubusercontent.com/inakaegg/zh-ja-dict/main/data/ja-zh/glosses.jsonl
"""
import json
import pathlib
import re
import struct
import sys
import zlib

root = pathlib.Path(__file__).resolve().parent
source = pathlib.Path(sys.argv[1])
entries = json.loads(source.read_text(encoding="utf8"))


def parse(value):
    rest = value.strip()
    reading = pos = ""
    match = re.match(r"^[（(]([^）)]*)[）)]\s*", rest)
    if match:
        reading = match.group(1)
        rest = rest[match.end():]
    reading = re.sub(r"[0-9①-⑳⓪]", "", reading).strip()
    rest = re.sub(r"^[0-9①-⑳⓪]+\s*", "", rest)
    match = re.match(r"^【([^】]*)】\s*", rest)
    if match:
        pos = match.group(1)
        rest = rest[match.end():]
    else:
        match = re.match(
            r"^(名词|动词|形容动词|形容词|副词|接续词|感叹词|连体词|代词|数词|助词|助动词|"
            r"接头词|接尾词|惯用语|イ形|ナ形|名·他动3|他动[123]|自动[123]|他动|自动)\s+",
            rest,
        )
        if match:
            pos = match.group(1)
            rest = rest[match.end():]
    return reading.strip(), pos.strip(), rest.strip()


table = {}
for word, value in entries.items():
    if not word.strip() or any(c in word for c in "\t\r\n"):
        continue
    reading, pos, gloss = parse(value)
    if re.fullmatch(r"[A-Za-z .\-]+", reading or ""):
        reading = ""
    table[word] = (reading, pos, gloss)

if len(sys.argv) > 2:
    added = 0
    for line in pathlib.Path(sys.argv[2]).read_text(encoding="utf8").splitlines():
        if not line.strip():
            continue
        item = json.loads(line)
        word = item.get("word", "").strip()
        if not word or word in table or any(c in word for c in "\t\r\n"):
            continue
        gloss = "；".join(
            x.get("s", "").strip() for x in item.get("zh", []) if x.get("s", "").strip()
        )
        if gloss:
            table[word] = ("", "", gloss)
            added += 1
    print("supplement", added)

lines = []
for word in sorted(table):
    reading, pos, gloss = table[word]
    fields = [word, reading, pos, gloss]
    lines.append("\t".join(x.replace("\n", " ").replace("\t", " ") for x in fields))
data = ("\n".join(lines) + "\n").encode("utf8")
out = root.parent / "languagedata" / "readings" / "ja-zh.z"
out.parent.mkdir(parents=True, exist_ok=True)
out.write_bytes(struct.pack(">I", len(data)) + zlib.compress(data, 9))
print("ja-zh.z", len(lines), out.stat().st_size)
