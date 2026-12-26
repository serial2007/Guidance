"""Check actual export-test files offline, independently of the Qt layout.

Run export-test with GUIDANCE_GRID_SHOTS set to a fresh output directory,
then run python tests/probes/export-output.py DIRECTORY [DIRECTORY ...].
Use two directories to compare geometry from the same setup in both modes.
Only this optional check needs PyMuPDF. The normal CTest probe uses Qt alone.
"""

import re
import sys
from pathlib import Path

try:
    import pymupdf as pdf
except ImportError:
    sys.exit("The optional export-output check needs PyMuPDF.")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def ink(page, rect):
    image = page.get_pixmap(matrix=pdf.Matrix(3, 3), clip=rect, colorspace=pdf.csGRAY)
    return sum(value < 180 for value in image.samples)


def inspect_dirty(path):
    mode = path.stem.split("-")[1]
    expected = [f"DirtyRow{i:03}" for i in range(128)]
    if mode == "body":
        expected[64] = "DirtyEdited"
    expected[64:64] = ["DirtyMiddle", "DirtyBold"]
    expected = ["DirtyStart", *expected, "DirtyEnd"]
    with pdf.open(path) as doc:
        text = "".join(page.get_text() for page in doc)
        require(re.findall(r"Dirty\w+", text) == expected, "missing, repeated or reordered dirty rows")
        for marker in ["## DirtyMiddle", "**DirtyBold**", "# DirtyEnd"]:
            require((marker in text) == (mode == "insert"), f"stale fence formatting for {marker}")
        words = [(i, word[4].strip("*"), pdf.Rect(word[:4])) for i, page in enumerate(doc)
                 for word in page.get_text("words")]
        pages = []
        for token in ["DirtyStart", "DirtyMiddle", "DirtyBold", "DirtyEnd"]:
            hits = [(i, rect) for i, word, rect in words if word == token]
            require(len(hits) == 1, f"expected one {token}")
            i, rect = hits[0]
            require(doc[i].rect.contains(rect) and ink(doc[i], rect) > 8, f"clipped or missing {token}")
            pages.append(i)
        require(pages[0] == 0 < pages[1] <= pages[2] < pages[3] == len(doc)-1, "dirty page order")
        print(f"{path}: {len(doc)} pages, complete dirty rows and fence formatting OK")
        return tuple(pages)


def inspect(path):
    with pdf.open(path) as doc:
        words = [(i, word[4], pdf.Rect(word[:4])) for i, page in enumerate(doc)
                 for word in page.get_text("words")]
        require(len(doc) >= 4, "incomplete pagination")

        def locate(token):
            matches = [(i, rect) for i, word, rect in words if word == token]
            require(len(matches) == 1, f"expected one {token}, found {len(matches)}")
            i, rect = matches[0]
            require(doc[i].rect.contains(rect) and ink(doc[i], rect) > 8,
                    f"missing or clipped ink for {token}")
            return i, rect

        first, _ = locate("PrintStart")
        middle, _ = locate("PrintMiddle")
        tail, _ = locate("PrintObjects")
        last, _ = locate("PrintEnd")
        require(first == 0 < middle < tail <= last, "heading order")
        if path.name == "unsaved.pdf":
            last, _ = locate("UnsavedSourceTail")
        require(last == len(doc) - 1, "last heading missing from final page")
        if path.name.startswith("cold-"):
            ids = [word for _, word, _ in words if word.startswith("Body")]
            require(ids == [f"Body{i:03}" for i in range(256)], "missing, duplicate or reordered paragraphs")
        else:
            count = sum(page.get_text().count("One complete paragraph.") for page in doc)
            require(count == 256, f"expected 256 paragraphs, found {count}")

        # Require the table's second row, including the boundary between
        # the two columns. Text surviving a lost grid is not sufficient.
        left_page, left = locate("TableTail")
        right_page, right = locate("Complete")
        require(left_page == right_page and left.x1 < right.x0 and
                abs(left.y0 - right.y0) < 2, "missing table row")
        borders = [item["rect"] for item in doc[left_page].get_drawings()]
        y = (left.y0 + left.y1) / 2
        vertical = [r for r in borders if r.width < 3 and r.y0 < y < r.y1 and
                    ink(doc[left_page], r + (-0.5, 0, 0.5, 0)) > 12]
        require(any(r.x0 < left.x0 for r in vertical) and
                any(left.x1 < r.x0 < right.x0 for r in vertical) and
                any(right.x1 < r.x0 for r in vertical), "missing table borders")

        base_page, base = locate("明日")
        ruby_page, ruby = locate("あした")
        require(base_page == ruby_page and ruby.y0 < base.y0 and ruby.y1 < base.y1 and
                base.x0 < (ruby.x0 + ruby.x1) / 2 < base.x1, "reading detached from base text")
        # Exclude the base glyphs when checking that the reading actually printed.
        ruby.y1 = min(ruby.y1, base.y0)
        require(ink(doc[ruby_page], ruby) > 8, "invisible reading")

        math_page, label = locate("FormulaTail")
        page = doc[math_page]
        equation = [(word, rect) for i, word, rect in words if i == math_page and
                    re.fullmatch(r"x\^2\+\d+", word)]
        require(len(equation) == 1, "missing searchable equation")
        tex, rect = equation[0]
        require(label.x1 <= rect.x0 and ink(page, rect) > 30, "no visible formula")
        paths = [item for item in page.get_drawings() if item["rect"].intersects(rect)]
        require(len(paths) >= 3, "no vector equation")
        hidden = "".join("".join(chr(c[0]) for c in span["chars"]) for span in page.get_texttrace()
                         if span["opacity"] == 0)
        require(tex in hidden, "missing transparent formula source")

        photos = [(i, pdf.Rect(info["bbox"])) for i, page in enumerate(doc)
                  for info in page.get_image_info() if (info["width"], info["height"]) == (63, 31)]
        require(len(photos) == 1, "missing or duplicate photo")
        photo_page, box = photos[0]
        photo = doc[photo_page].get_pixmap(clip=box, colorspace=pdf.csRGB)
        for x, y in [(1, 1), (9, 1), (5, 5), (1, 9), (9, 9)]:
            rgb = photo.pixel(photo.width * x // 10, photo.height * y // 10)
            require(all(abs(a-b) < 8 for a, b in zip(rgb, (66, 126, 196))),
                    "missing or clipped photo pixels")
        code_page, _ = locate("CodeTail")
        require(tail <= left_page <= base_page <= math_page <= photo_page <= code_page <= last,
                "tail objects out of order")
        print(f"{path}: {len(doc)} pages, 256 paragraphs, table, ruby, vector formula, photo, code OK")
        return (len(doc), first, middle, tail, last, left_page, right_page,
                *(round(x, 1) for rect in (left, right, base, ruby, label, box) for x in rect))


if __name__ == "__main__":
    if not sys.argv[1:]:
        sys.exit(__doc__)
    positions = {}
    for directory in sys.argv[1:]:
        dirty = [f"dirty-{mode}-{writer}.pdf" for mode in ("body", "insert", "delete")
                 for writer in ("print", "export")]
        for filename in ["cold-print.pdf", "cold-export.pdf", "print.pdf", "complete.pdf", "unsaved.pdf", *dirty]:
            target = Path(directory, filename)
            try:
                geometry = inspect_dirty(target) if filename in dirty else inspect(target)
                require(positions.setdefault(filename, geometry) == geometry,
                        "pagination or table geometry depends on the active screen layout")
            except (ValueError, OSError) as error:
                sys.exit(f"{target}: {error}")
