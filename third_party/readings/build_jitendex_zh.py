"""Build external Chinese dictionary tables from jitendex-yomitan-zh.

Usage:
  python3 third_party/readings/build_jitendex_zh.py <term-bank-dir> \
      third_party/languagedata/readings/ja-zh.z \
      third_party/languagedata/readings/ja-zh-extra.z \
      third_party/languagedata/readings/ja-zh-alias.z \
      third_party/languagedata/readings/ja-zh-reading.z

The term-bank directory contains term_bank_*.json extracted from
jitendex-yomitan-zh-full-review-dedup-20260927.zip. Only headword, reading,
part of speech, Chinese glosses, variant aliases and reading index are kept;
example sentences and attribution nodes are omitted. Missing readings and
parts of speech in ja-zh.z are filled in place without replacing its glosses.
"""
import glob
import json
import pathlib
import re
import struct
import sys
import urllib.parse
import zlib

POS_MAP = {
    "n": "名词", "vs": "サ変", "vs-i": "サ変", "vs-s": "サ変", "vs-c": "サ変",
    "vt": "他动", "vi": "自动", "vk": "カ変", "vz": "ザ変", "v-unspec": "动词",
    "vr": "ラ变", "vn": "ナ变", "adj-i": "イ形", "adj-ix": "イ形", "adj-na": "ナ形",
    "adj-no": "连体", "adj-pn": "连体词", "adj-f": "连体", "adj-t": "タル形",
    "adj-ku": "ク形", "adj-shiku": "シク形", "adj-nari": "ナリ形",
    "adv": "副词", "adv-to": "副词", "prt": "助词", "aux-v": "助动词",
    "aux": "助动词", "aux-adj": "补助形容词", "cop": "系词", "exp": "惯用语",
    "pref": "接头词", "suf": "接尾词", "n-pref": "接头词", "n-suf": "接尾词",
    "ctr": "量词", "pn": "代词", "int": "感叹词", "conj": "接续词", "num": "数词",
    "v1": "一段", "v2": "二段", "v4": "四段", "v5": "五段",
}
SKIP = ("extra-info", "attribution", "forms", "xref", "xref-glossary",
        "info-gloss", "reference-label")


def text_of(node):
    if isinstance(node, str):
        return node
    if isinstance(node, list):
        return "".join(text_of(x) for x in node)
    if isinstance(node, dict):
        tag = node.get("tag")
        content = node.get("content")
        data = node.get("data") or {}
        if tag == "rt":
            return ""
        if tag == "ruby":
            if isinstance(content, list) and content:
                return text_of(content[0])
            return text_of(content)
        if tag == "br":
            return "\n"
        if isinstance(data, dict) and data.get("content") in SKIP:
            return ""
        return text_of(content)
    return ""


def parse_glossary(glossary):
    glosses, pos = [], []

    def walk(node, in_glossary=False):
        if isinstance(node, str):
            if in_glossary:
                glosses.append(node)
            return
        if isinstance(node, list):
            for item in node:
                walk(item, in_glossary)
            return
        if isinstance(node, dict):
            data = node.get("data") or {}
            key = data.get("content") if isinstance(data, dict) else None
            tag = node.get("tag")
            if tag == "span" and key == "part-of-speech-info":
                value = data.get("code", "")
                if value:
                    pos.append(value)
                return
            if tag == "ul" and key == "glossary":
                walk(node.get("content"), True)
                return
            if tag == "li" and in_glossary:
                value = text_of(node.get("content")).strip()
                if value:
                    glosses.append(value)
                return
            if key in SKIP:
                return
            walk(node.get("content"), in_glossary)

    walk(glossary)
    clean = []
    for value in glosses:
        value = re.sub(r"\s+", " ", value).strip()
        value = re.sub(r"（[^（）]*例[^（）]*）", "", value)
        if value and value not in clean:
            clean.append(value)
    return clean, pos


def find_redirect(node):
    if isinstance(node, dict):
        href = node.get("href", "")
        if isinstance(href, str) and "query=" in href:
            query = urllib.parse.parse_qs(urllib.parse.urlparse(href).query).get("query")
            if query:
                return query[0]
        for value in node.values():
            found = find_redirect(value)
            if found:
                return found
    elif isinstance(node, list):
        for value in node:
            found = find_redirect(value)
            if found:
                return found
    return None


def redirect_target(glossary):
    target = find_redirect(glossary)
    if target:
        return target
    if isinstance(glossary, list):
        for item in glossary:
            if (isinstance(item, list) and len(item) >= 2 and isinstance(item[0], str) and
                    isinstance(item[1], list) and
                    any("redirected from" in str(x) for x in item[1])):
                return item[0]
    return None


def mapped_pos(pos):
    out = []
    for key in pos:
        mapped = POS_MAP.get(key, POS_MAP.get(key[:2], ""))
        if mapped and mapped not in out:
            out.append(mapped)
    return "·".join(out[:3])


def hiragana_key(value):
    return "".join(chr(ord(c) - 0x60) if "ァ" <= c <= "ヶ" else c for c in value)


def kana_only(value):
    return bool(value) and all("ぁ" <= c <= "ゖ" or "ァ" <= c <= "ヶ" or c == "ー" for c in value)


def write_z(path, lines):
    raw = ("\n".join(lines) + "\n").encode("utf8")
    pathlib.Path(path).write_bytes(struct.pack(">I", len(raw)) + zlib.compress(raw, 9))
    print(pathlib.Path(path).name, len(lines), len(raw), pathlib.Path(path).stat().st_size)


def main():
    banks, existing_path, extra_out, alias_out, reading_out = sys.argv[1:6]
    raw = zlib.decompress(pathlib.Path(existing_path).read_bytes()[4:]).decode("utf8")
    primary = {line.split("\t", 1)[0]: line.split("\t") for line in raw.splitlines()}
    existing = set(primary)

    entries = {}
    aliases = {}
    for path in sorted(glob.glob(str(pathlib.Path(banks) / "term_bank_*.json"))):
        with open(path, encoding="utf8") as stream:
            rows = json.load(stream)
        for row in rows:
            term, reading, sequence = row[0], row[1], row[6]
            if not term or len(term) > 40 or term.isspace():
                continue
            if all(not c.isalnum() and not ("\u3040" <= c <= "\u30ff") and
                   not ("\u4e00" <= c <= "\u9fff") for c in term):
                continue
            # Collect every Jitendex term for the reading index, including
            # entries that the legacy small table already contains.
            glosses, pos = parse_glossary(row[5])
            if glosses or term in existing:
                item = entries.setdefault(term, {}).get(sequence)
                if item is None:
                    item = {"readings": [], "glosses": [], "pos": [],
                            "score": row[4]}
                    entries[term][sequence] = item
                if reading and reading not in item["readings"]:
                    item["readings"].append(reading)
                for gloss in glosses:
                    if gloss not in item["glosses"] and len(item["glosses"]) < 8:
                        item["glosses"].append(gloss)
                for value in pos:
                    if value not in item["pos"] and len(item["pos"]) < 12:
                        item["pos"].append(value)
                continue
            target = redirect_target(row[5])
            if target and target != term:
                aliases[term] = target

    extra_terms = set()
    extra_lines = []
    for term in sorted(entries):
        items = sorted(entries[term].items(),
                       key=lambda pair: (-pair[1]["score"], pair[0]))
        readings, glosses, pos = [], [], []
        for _, item in items:
            for reading in item["readings"]:
                if reading and reading not in readings and len(readings) < 3:
                    readings.append(reading)
            for gloss in item["glosses"]:
                if gloss not in glosses and len(glosses) < 6:
                    glosses.append(gloss)
            for value in item["pos"]:
                if value not in pos and len(pos) < 8:
                    pos.append(value)
        if term in existing:
            fields = primary[term]
            fields[1] = fields[1] or "/".join(readings)
            fields[2] = fields[2] or mapped_pos(pos)
            continue
        if not glosses:
            continue
        gloss = "；".join(glosses)
        if len(gloss) > 260:
            gloss = gloss[:258] + "…"
        fields = [term, "/".join(readings), mapped_pos(pos), gloss]
        extra_lines.append("\t".join(x.replace("\n", " ").replace("\t", " ") for x in fields))
        extra_terms.add(term)
    write_z(existing_path, ["\t".join(fields) for fields in primary.values()])
    write_z(extra_out, extra_lines)

    def resolve(term):
        seen = set()
        while term in aliases and term not in seen:
            seen.add(term)
            term = aliases[term]
        return term

    known = existing | extra_terms
    alias_lines = []
    for alias in sorted(aliases):
        if len(alias) < 2 or alias in existing or alias in extra_terms:
            continue
        target = resolve(aliases[alias])
        if target in known:
            alias_lines.append(alias + "\t" + target)
    write_z(alias_out, alias_lines)

    # reading → canonical headword. Existing curated entries outrank
    # Jitendex supplement entries; within Jitendex prefer higher priority
    # score, a known POS and the shorter spelling.
    candidates = {}

    def add_candidate(reading, term, rank):
        if not reading or len(reading) < 2 or not kana_only(reading):
            return
        key = hiragana_key(reading)
        current = candidates.get(key)
        if current is None or rank > current[0]:
            candidates[key] = (rank, term)

    for term, readings, pos, _ in primary.values():
        rank_base = 1_000_000 + (10 if pos else 0) + max(
            (item["score"] for item in entries.get(term, {}).values()), default=0)
        for reading in readings.split("/"):
            rank = rank_base - len(term)
            add_candidate(reading.strip(), term, rank)
    for term in sorted(extra_terms):
        items = entries[term]
        best = max(item["score"] for item in items.values())
        pos = any(item["pos"] for item in items.values())
        for item in items.values():
            for reading in item["readings"]:
                rank = best + (10 if pos else 0) - len(term)
                add_candidate(reading.strip(), term, rank)
    reading_lines = [key + "\t" + candidates[key][1] for key in sorted(candidates)]
    write_z(reading_out, reading_lines)


if __name__ == "__main__":
    main()
