"""Build a compact English-Chinese dictionary table from ECDICT (MIT).

Usage:
  python3 third_party/readings/build_english.py <ecdict.csv> <output-dir>

Selects the 20,000 most frequent common English headwords plus the inflected
forms listed in ECDICT's exchange column.
"""
import csv
import pathlib
import re
import struct
import sys
import zlib


def write_z(path, lines):
    raw = ("\n".join(lines) + "\n").encode("utf8")
    pathlib.Path(path).write_bytes(struct.pack(">I", len(raw)) + zlib.compress(raw, 9))
    print(pathlib.Path(path).name, len(lines), len(raw), pathlib.Path(path).stat().st_size)


def rank(row):
    values = []
    for key in ("frq", "bnc"):
        try:
            value = int(row.get(key, "0") or 0)
        except ValueError:
            value = 0
        if value > 0:
            values.append(value)
    return min(values) if values else None


def main():
    source, out_dir = sys.argv[1], pathlib.Path(sys.argv[2])
    entries = {}
    forms = {}
    with open(source, encoding="utf8", newline="") as stream:
        for row in csv.DictReader(stream):
            word = (row.get("word") or "").strip()
            if not re.fullmatch(r"[A-Za-z][A-Za-z'-]*", word):
                continue
            translation = (row.get("translation") or "").strip()
            if not translation:
                continue
            frequency = rank(row)
            if frequency is None or frequency > 20000:
                continue
            head = word.lower()
            lines = []
            for line in translation.replace("\\n", "\n").splitlines():
                line = line.strip()
                if line and not line.startswith("[网络]"):
                    lines.append(line)
            gloss = "\n".join(lines)[:240]
            if not gloss:
                continue
            phonetic = (row.get("phonetic") or "").strip()
            if head not in entries or frequency < entries[head][0]:
                entries[head] = (frequency, phonetic, gloss)
            for item in (row.get("exchange") or "").split("/"):
                if ":" not in item:
                    continue
                tag, value = item.split(":", 1)
                if tag not in {"p", "d", "i", "3", "s", "r", "t"}:
                    continue
                form = value.strip().lower()
                if not re.fullmatch(r"[a-z][a-z'-]*", form) or form == head:
                    continue
                current = forms.get(form)
                if current is None or frequency < current[0]:
                    forms[form] = (frequency, head)
    out_dir.mkdir(parents=True, exist_ok=True)
    lines = []
    for head in sorted(entries):
        _, phonetic, gloss = entries[head]
        lines.append("\t".join(x.replace("\n", "\\n").replace("\t", " ")
                               for x in [head, phonetic, "", gloss]))
    write_z(out_dir / "en-zh.z", lines)
    form_lines = []
    for form in sorted(forms):
        base = forms[form][1]
        if base in entries and form not in entries:
            form_lines.append(form + "\t" + base)
    write_z(out_dir / "en-forms.z", form_lines)


if __name__ == "__main__":
    main()
