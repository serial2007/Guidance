"""Rebuild the offline reading tables. No Python or network access at runtime."""
import collections
import hashlib
import json
from pathlib import Path
import struct
import sys
import urllib.request
import zipfile
import zlib

root = Path(__file__).resolve().parent
cache = Path(sys.argv[1])
cache.mkdir(parents=True, exist_ok=True)


def source(name, url, digest):
    path = cache / name
    if not path.exists():
        with urllib.request.urlopen(url) as response:
            path.write_bytes(response.read())
    if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
        raise ValueError("Unexpected source data for " + name)
    return path


def write(name, entries):
    # Sorted UTF-8 lines. One field per code point. A dash extends a
    # non-decomposable reading, a dot skips literal kana.
    data = ''.join(k + '\t' + ' '.join(entries[k]) + '\n' for k in sorted(entries)).encode()
    data_dir = root.parent / 'languagedata' / 'readings'
    data_dir.mkdir(parents=True, exist_ok=True)
    (data_dir / name).write_bytes(struct.pack('>I', len(data)) + zlib.compress(data, 9))
    print(name, len(entries))


def hiragana(s):
    return ''.join(chr(ord(c) - 96) if 'ァ' <= c <= 'ヶ' else c for c in s)


def han(c):
    return '㐀' <= c <= '䶿' or '一' <= c <= '鿿' or '豈' <= c <= '﫿' or 0x20000 <= ord(c) <= 0x3347f


unihan = zipfile.ZipFile(source('unihan', 'https://www.unicode.org/Public/17.0.0/ucd/Unihan.zip',
    'f7a48b2b545acfaa77b2d607ae28747404ce02baefee16396c5d2d7a8ef34b5e'))
phrases = source('pinyin', 'https://raw.githubusercontent.com/mozillazg/phrase-pinyin-data/v0.20.1/pinyin.txt',
    '8dc18f4d07772759d8a96ca3a0882d5aa8b5db012fe654c71ed5e48a6a457aa8')
jp = zipfile.ZipFile(source('jp.zip',
    'https://github.com/Doublevil/JmdictFurigana/releases/download/2.3.1%2B2026-11-25/JmdictFurigana.json.zip',
    '6d35f54965f66c6a27bdea4b75ce1edd0fc4f9f7e6f773403fb297377ea315e8'))
words = json.loads(jp.read('JmdictFurigana.json'))
zh, ja = {}, {}
native = collections.defaultdict(list)
sounds = collections.defaultdict(set)
for line in unihan.read('Unihan_Readings.txt').decode().splitlines():
    if not line.startswith('U+'):
        continue
    code, field, values = line.split('\t')
    ch = chr(int(code[2:], 16))
    if field == 'kMandarin':
        zh[ch] = [values.split()[0]]
    elif field == 'kJapanese':
        ja[ch] = [hiragana(values.split()[0])]
        native[ch] = [v for v in values.split() if 'ぁ' <= v[0] <= 'ゖ']
        sounds[ch].update(map(hiragana, values.split()))
for row in phrases.read_text(encoding='utf8').splitlines():
    if row.startswith('#'):
        continue
    word, _, reading = row.partition(': ')
    if word and len(word) == len(reading.split()) and all(map(han, word)):
        zh.setdefault(word, reading.split())
write('zh.z', zh)

for entry in words:
    for part in entry['furigana']:
        if len(part['ruby']) == 1 and part.get('rt'):
            sounds[part['ruby']].add(hiragana(part['rt']))


def align(base, reading):
    # Prefer dictionary boundaries. For compound groups, only split when
    # supported by per-character readings and an unambiguous boundary.
    if len(base) == 1:
        return [reading]
    paths = {0: []}
    for i, ch in enumerate(base):
        nxt = {}
        for pos, path in paths.items():
            for sound in sounds[ch]:
                if not reading.startswith(sound, pos):
                    continue
                end = pos + len(sound)
                nxt[end] = None if end in nxt or path is None else path + [sound]
        paths = nxt
    if paths.get(len(reading)):
        return paths[len(reading)]
    # A contracted first reading may drop its final mora. Require a
    # complete reading for the second character, never split by length.
    if len(base) == 2:
        candidates = {(a[:-1], reading[len(a)-1:]) for a in sounds[base[0]]
                      if len(a) > 1 and reading.startswith(a[:-1]) and reading[len(a)-1:] in sounds[base[1]]}
        if len(candidates) == 1:
            return list(candidates.pop())
    return [reading] + ['-'] * (len(base) - 1)


lexicon = {}
stems = collections.defaultdict(collections.Counter)
for entry in words:
    word = hiragana(entry['text'])
    if not word or not han(word[0]) or len(word) > 20:
        continue
    values = []
    for part in entry['furigana']:
        base = hiragana(part['ruby'])
        if base and all(map(han, base)) and part.get('rt'):
            rt = hiragana(part['rt'])
            if not all('ぁ' <= c <= 'ゖ' or c == 'ー' for c in rt):
                break
            values.extend(align(base, rt))
        elif all('ぁ' <= c <= 'ゖ' or c == 'ー' for c in base):
            values.extend(['.'] * len(base))
        else:
            break
    if len(values) != len(word) or ''.join(a['ruby'] for a in entry['furigana']) != entry['text']:
        continue
    if word not in lexicon or (len(word) == 1 and values[0] in native[word] and lexicon[word][0] not in native[word]):
        lexicon[word] = values
    if values[-1] == '.' and len(word) > 2 and values[-2] == '.':
        stems[word[:-1]][tuple(values[:-1])] += 1
for word, choices in stems.items():
    lexicon.setdefault(word, list(choices.most_common(1)[0][0]))
ja.update(lexicon)
write('ja.z', ja)

# A kana-free phrase shared by both languages is inherently ambiguous.
# Keep only orthographic hints here, not a list of special-case words.
hints = set()
japanese_chars = set(''.join(ja))
simplified_only = set()
for line in unihan.read('Unihan_Variants.txt').decode().splitlines():
    if '\tkTraditionalVariant\t' in line:
        code, _, traditional = line.split('\t')
        ch = chr(int(code[2:], 16))
        if ch in zh and ch not in japanese_chars and any(t != code for t in traditional.split()):
            simplified_only.add(ch)
    if '\tkSimplifiedVariant\t' in line:
        code, _, simplified = line.split('\t')
        ch = chr(int(code[2:], 16))
        # Unihan also lists identity mappings for characters shared by
        # traditional and simplified writing. They provide no language hint.
        if code not in simplified.split() and ch in ja:
            hints.add(ch)
data_dir = root.parent / 'languagedata' / 'readings'
data_dir.mkdir(parents=True, exist_ok=True)
(data_dir / 'variants.txt').write_text(''.join(sorted(hints)), encoding='utf8')
(data_dir / 'simplified.txt').write_text(''.join(sorted(simplified_only)), encoding='utf8')
