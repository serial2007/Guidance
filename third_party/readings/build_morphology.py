"""Build the offline Japanese lattice (numpy, kanjize 1.6.1, pyopenjtalk-plus 0.4.1.post11).

Run after build.py: python3 build_morphology.py unidic-lite-1.0.8/unidic_lite/dicdir
unidic-lite-1.0.8.tar.gz SHA256:
db9d4572d9fdd4d00a97949d4b0741ec480ee05a7e7e2e32f547500dae27b245
"""
from collections import Counter, defaultdict
from pathlib import Path
import re
import struct
import sys
import unicodedata
import zlib

import numpy as np
import pyopenjtalk
from kanjize import kanji2number, number2kanji

root = Path(__file__).resolve().parents[1] / "languagedata" / "readings"
han = r"[㐀-鿿々豈-﫿]"
kana = str.maketrans({n: n - 96 for n in range(0x30a1, 0x30f7)})


def aligned(word, reading, known):
    # Keep JMdict's per-character boundaries only for the selected reading.
    # A single group is safer than guessing a split for an irregular compound.
    fields = known.get(word)
    if fields and "".join(c if v == "." else "" if v == "-" else v
                          for c, v in zip(word, fields)) == reading:
        return " ".join(fields)
    runs = re.findall(r"[^ぁ-ゖー]+|[ぁ-ゖー]+", word)
    pattern = "".join(s if re.match("[ぁ-ゖー]", s) else "(.+?)" for s in runs)
    match = re.fullmatch(pattern, reading)
    if not match:
        return ""
    sounds = iter(match.groups())
    parts = []
    for run in runs:
        if re.match("[ぁ-ゖー]", run):
            parts.extend(["."] * len(run))
            continue
        sound = next(sounds)
        fields = known.get(run, [])
        if "".join(fields).replace("-", "") == sound:
            parts.extend(fields)
        else:
            parts.extend([sound] + ["-"] * (len(run) - 1))
    return " ".join(parts)


def sound(node):
    pron = node["pron"].replace("’", "")
    return (node["read"] if "ー" in pron else pron).translate(kana)


def build_numbers(counters, known, entries, engine):
    # Index only complete, non-numeric dictionary headwords. Do not form
    # new combinations by multiplying a list of numbers by a list of units.
    numbers = {}
    for word, (reading, pos) in entries.items():
        choices = reading.translate(kana).split("/")
        reading = choices[0]
        if not re.fullmatch("[ぁ-ゖー]+", reading):
            continue
        match = re.fullmatch(r"(\d+)([ぁ-ゖァ-ヶー㐀-鿿々]+)", word)
        if match:
            digits = unicodedata.normalize("NFKC", match[1])
            unit = match[2]
            numeric = number2kanji(int(digits))
        elif re.search(r"\d", word):
            if word.isdigit() or not re.fullmatch(r"[\dぁ-ゖァ-ヶー㐀-鿿々]+", word):
                continue
            key = unicodedata.normalize("NFKC", word)
            spelling = re.sub(r"\d+", lambda m: number2kanji(int(m[0])), key)
            fields = aligned((spelling if len(spelling) == len(key) else key).translate(kana),
                             reading, known)
            if not fields:
                fields = reading + " -" * (len(key) - 1)
            numbers[key] = ((True, bool(pos)), word + "\t" + fields)
            continue
        else:
            cut = 0
            while cut < len(word) and unicodedata.numeric(word[cut], -1) >= 0:
                cut += 1
            numeric, unit = word[:cut], word[cut:]
            if not numeric or unit not in counters:
                continue
            try:
                value = kanji2number(numeric)
            except ValueError:
                continue
            if number2kanji(value) != numeric:
                continue
            digits = str(value)
        key = digits + unit
        rank = (bool(match), bool(pos))
        if key in numbers and rank <= numbers[key][0]:
            continue
        # A kanji spelling is not necessarily a count. Require independent
        # agreement on the numeral + counter reading for decimal aliases.
        nodes = engine.run_frontend(key)
        split = len(nodes) > 1 and nodes[-1]["string"] == unit and nodes[-1]["pos_group2"] == "助数詞"
        counted = "".join(map(sound, nodes))
        if not match and counted not in choices:
            continue
        parts = known.get(numeric + unit, [])
        grouped = parts and parts[len(numeric)] == "-"
        if not match or (split and not grouped and counted in choices):
            reading = counted
        if parts and "".join(parts).replace("-", "") == reading and parts[len(numeric)] != "-":
            head = "".join(parts[:len(numeric)]).replace("-", "")
            tail = parts[len(numeric):]
        elif split and reading == counted:
            head = "".join(map(sound, nodes[:-1]))
            tail = aligned(unit.translate(kana), sound(nodes[-1]), known).split()
            if not tail:
                tail = [sound(nodes[-1])] + ["-"] * (len(unit)-1)
        elif reading.endswith(unit.translate(kana)):
            head, tail = reading[:-len(unit)], ["."] * len(unit)
        else:
            head, tail = reading, ["-"] * len(unit)
        if head:
            numbers[key] = rank, word + "\t" + " ".join([head] + ["-"] * (len(digits)-1) + tail)
    raw = "".join(f"{k}\t{v}\n" for k, (_, v) in sorted(numbers.items())).encode()
    out = root / "ja-numbers.z"
    out.write_bytes(struct.pack(">I", len(raw)) + zlib.compress(raw, 9))
    print(out.name, len(numbers), "forms,", out.stat().st_size, "bytes")


def build_counts(counters, suffixes, known, engine):
    # Productive readings are separate from dictionary headwords. Use a
    # preceding group to learn counter sandhi without lexical exceptions
    # that only apply when the last component is the entire numeral.
    for unit in suffixes - counters:
        if any(row.split(",")[3] == "助数詞" for row in engine.run_mecab("1" + unit)
               if row.startswith(unit + ",")):
            counters.add(unit)

    forms = {}
    group = 10**4
    prefix = engine.run_frontend(str(group))
    values = [0] + [n * 10**p for p in range(4) for n in range(1, 10)]
    for value in values:
        for unit in ["", *sorted(counters)]:
            nodes = engine.run_frontend(str(group + value if value else value) + unit)
            if value:
                if [n["string"] for n in nodes[:len(prefix)]] != [n["string"] for n in prefix]:
                    continue
                nodes = nodes[len(prefix):]
            cut = 0
            while cut < len(nodes) and nodes[cut]["pos_group1"] == "数":
                cut += 1
            head = "".join(map(sound, nodes[:cut]))
            if not re.fullmatch("[ぁ-ゖー]+", head):
                continue
            if not unit:
                forms[str(value)] = head
            elif "".join(n["string"] for n in nodes[cut:]) == unit:
                tail = "".join(map(sound, nodes[cut:]))
                if not re.fullmatch("[ぁ-ゖー]+", tail):
                    continue
                fields = aligned(unit.translate(kana), tail, known) or tail + " -" * (len(unit)-1)
                forms[str(value) + unit] = head + " " + fields
    for power in range(4, 20, 4):
        nodes = engine.run_frontend(str(10**power))
        if len(nodes) != 2:
            continue
        marker = "e" + str(power)
        forms[marker] = sound(nodes[-1])
        for value in values[1:]:
            nodes = engine.run_frontend(str(value * 10**power))
            forms[str(value) + marker] = "".join(map(sound, nodes))
    raw = "".join(f"{k}\t{v}\n" for k, v in sorted(forms.items())).encode()
    out = root / "ja-counts.z"
    out.write_bytes(struct.pack(">I", len(raw)) + zlib.compress(raw, 9))
    print(out.name, len(forms), "components,", out.stat().st_size, "bytes")


def compound_readings(known, loans, nouns, places, alternants):
    # Count distinct dictionary compounds, not occurrences in running text.
    # A boundary is evidence only if the left member is itself a noun and
    # the furigana alignment separates the two members.
    votes = defaultdict(Counter)
    foreign = defaultdict(Counter)
    geographic = defaultdict(Counter)
    for word, fields in known.items():
        # A lone kanji can be a bound root. Require an independent stem,
        # not a possible split inside a two-kanji word or a verb form.
        for i in range(2, len(word)):
            tail = word[i:]
            if (tail in alternants and word[:i] in nouns and fields[i] != "-"
                    and re.fullmatch(han + "+", word[:i])):
                parts = " ".join(fields[i:]).encode()
                votes[tail][parts] += 1
                if word[:i] in places:
                    geographic[tail][parts] += 1
    for tail, sound in loans.values():
        fields = aligned(tail, sound, known)
        if fields:
            foreign[tail][fields.encode()] += 1

    def preferred(counts, choices):
        if counts:
            # UniDic can group multiple kanji under one reading even when
            # JMdict knows the individual boundaries. Compare sounds only.
            parts, n = counts.most_common(1)[0]
            if n > 1 and 2 * n > counts.total() and parts.replace(b" -", b"").replace(b" ", b"") in choices:
                return parts
        return b""

    result = {}
    for word, forms in alternants.items():
        for ctx, choices in forms.items():
            readings = tuple(preferred(table.get(word), choices) for table in (votes, foreign, geographic))
            if any(readings):
                result[word, ctx] = readings
    return result


def build(folder):
    lines = zlib.decompress((root / "ja.z").read_bytes()[4:]).decode().splitlines()
    known = {w: f.split() for w, f in (line.split("\t") for line in lines)}
    glosses = {}
    entries = {}
    loans = {}
    for name in ("ja-zh-extra.z", "ja-zh.z"):
        for line in zlib.decompress((root / name).read_bytes()[4:]).decode().splitlines():
            key, reading, pos, *_ = line.split("\t")
            glosses[key] = pos
            match = re.fullmatch(r"([ァ-ヶー]+)(" + han + r"[ぁ-ゖ㐀-鿿々]*)", key)
            if match and reading.startswith(match[1]):
                tail = reading.split("/")[0][len(match[1]):]
                if re.fullmatch("[ぁ-ゖー]+", tail):
                    loans[key] = match[2], tail
            if unicodedata.numeric(key[0], -1) >= 0 or re.search(r"\d", key):
                entries[key] = reading, pos
    data = (folder / "sys.dic").read_bytes()
    _, version, _, count, left, right, trie, tokens, _, _ = struct.unpack_from("<10I", data)
    if version != 102 or left != right or tokens != 16 * count:
        raise ValueError("Expected the unidic-lite 1.0.8 MeCab dictionary")
    start = 72 + trie
    features = start + tokens
    vocab = {}
    contexts = {0}
    counters = set()
    suffixes = set()
    nouns = set()
    places = set()
    alternants = defaultdict(lambda: defaultdict(set))
    inflections = defaultdict(set)
    for l, r, _, cost, offset, _ in struct.iter_unpack("<HHHhII", data[start:features]):
        i = features + offset
        f = data[i:data.index(0, i)].decode().split(",")
        if l != r or f[0] in ("記号", "補助記号") or f[4].startswith("文語"):
            continue
        word = unicodedata.normalize("NFC", f[8])
        if not re.fullmatch(r"[ぁ-ゖァ-ヶー㐀-鿿々豈-﫿]{1,24}", word):
            continue
        if f[2].startswith("助数詞"):
            counters.add(word)
        elif f[0] == "接尾辞" and f[1] == "名詞的" and re.search(han, word):
            suffixes.add(word)
        # kana (field 17), not pronunciation: 学校 is がっこう, not がっこー.
        parts = ""
        if re.search(han, word):
            reading = f[17].translate(kana)
            if not re.fullmatch(r"[ぁ-ゖー]+", reading):
                continue
            parts = aligned(word.translate(kana), reading, known)
            if not parts:
                continue
        # Retain the written lemma for conjugated words. For kana spellings
        # prefer a matching verb over a homophonous noun or determiner.
        base = ""
        if f[0] in ("動詞", "形容詞"):
            base = f[10]
            canonical = f[7].split("-")[0]
            if canonical in glosses and (not re.search(han, base) or base not in glosses):
                category = "动|変|段" if f[0] == "動詞" else "形"
                if not re.search(category, glosses.get(base, "")):
                    base = canonical
        # Token roles for grouping grammatical endings at the cursor.
        role = 0
        if f[0] == "助動詞" or f[1] in ("接続助詞", "副助詞") or f[0] == "接尾辞" and f[1] == "動詞的":
            role = 1
        elif f[1] == "非自立可能":
            role = 2
        elif f[2].startswith("サ変"):
            role = 3
        elif f[1] == "数詞":
            role = 4
        elif f[2] == "地名":
            role = 5
            places.add(word)
        elif f[0] == "名詞":
            role = 6
        elif f[0] == "接尾辞" and f[1] == "名詞的":
            role = 7
        elif f[0] == "接頭辞":
            role = 8
        if f[0] == "名詞" and f[1] != "数詞":
            nouns.add(word)
        # Equal connection IDs have the same Viterbi path. Preserve the
        # allomorphs UniDic marks as voiced and the readings of suffixes.
        if parts and (f[14] in ("基本形", "濁音形") or role == 7):
            alternants[word][l].add(parts.replace(" -", "").replace(" ", "").encode())
        variants = vocab.setdefault(word, {})
        rank = cost
        if parts and parts.split() == known.get(word):
            rank -= 1100
        if base and parts:
            inflections[word, l, base.encode()].add(parts.encode())
        if l not in variants or rank < variants[l][0]:
            variants[l] = rank, cost, parts.encode(), base.encode(), role
        contexts.add(l)

    compounds = compound_readings(known, loans, nouns, places, alternants)
    engine = pyopenjtalk.OpenJTalk(pyopenjtalk.OPEN_JTALK_DICT_DIR)
    build_numbers(counters, known, entries, engine)
    build_counts({w for w in counters if re.search(han + "|[ァ-ヶ]", w)}, suffixes, known, engine)
    # Preserve the context of a numeral even if no counter follows.
    number = next(int(line.split()[0]) for line in (folder / "left-id.def").read_text(
        encoding="utf8").splitlines() if line.endswith(" 名詞,数詞,*,*,*,*,*,*,*"))
    contexts.add(number)
    ids = sorted(contexts)
    index = {c: i for i, c in enumerate(ids)}
    matrix = np.fromfile(folder / "matrix.bin", dtype="<i2", offset=4).reshape(left, right)
    costs = np.clip(np.rint(matrix[np.ix_(ids, ids)] / 128), -128, 127).astype("i1")
    raw = bytearray(struct.pack("<4sHH", b"JRM5", len(ids), index[number]))
    raw += costs.tobytes()
    for word, variants in sorted(vocab.items()):
        key = word.encode()
        raw += struct.pack("<BB", len(key), len(variants)) + key
        for ctx, (_, cost, parts, base, role) in sorted(variants.items()):
            standalone = parts
            if (word, ctx) in compounds:
                common, loan, place = compounds[word, ctx]
                common = common or parts
                readings = (parts, common, loan or common, place or common)
                if len(set(readings)) > 1:
                    parts = b"\t".join(readings)
            # An inflected compound may select a different reading only if
            # the same UniDic surface, lemma and conjugation admit it.
            other = inflections.get((word, ctx, base))
            if other:
                parts += b"".join(b"|" + v for v in sorted(other - {standalone}))
            raw += struct.pack("<HhBBB", index[ctx], cost, len(parts), len(base), role) + parts + base
    out = root / "ja-morph.z"
    out.write_bytes(struct.pack(">I", len(raw)) + zlib.compress(raw, 9))
    print(out.name, len(vocab), "forms,", len(ids), "contexts,", out.stat().st_size, "bytes")


if __name__ == "__main__":
    build(Path(sys.argv[1]))
