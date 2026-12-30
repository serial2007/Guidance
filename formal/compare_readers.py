"""Compare an executable projection of the theorem with the native reader.

The proof is checked before this program runs. Neither side is told any
expected result. Only the original strings cross the process boundaries.
"""
from pathlib import Path
import json
import os
import subprocess
import tempfile

ROOT=Path(__file__).resolve().parents[1]
names="E tables cells code headings rules quote list task bold italic strike underline monospace ruby superscript subscript".split()


def corpus():
    grid="| A | B |\n|:---|---:|\n"
    sheet='<style id="table-1">\n#table-1 + table :is(th, td) { padding: 5px; }\n'
    yield from ["","ordinary text", "a\nb", "---", "# title", "Heading\n=====", "one\n\n---\n\ntwo",
                "a **bold** normal", "***both***","**unclosed","**a\nb**","~a~ and ~~b~~",
                "_under_", "snake_case", r"\*\*literal\*\*", "a `$raw$` b", "``outer ` inner``",
                "`unclosed", "``", "$", "$x", "$x$","$$x$$", "$$\nx+y\n$$", "$$\nx",
                r"\(x\)", "\\[\na+b\n\\]", "a $x_1**y$ b", r"\$price", "[text](local.md)",
                "![alt](pic.png)", "[x](", "[name][id]\n\n[id]: article.md",
                "[id]: x\n\n[a][id]", "[id]:", "[x][abc]\n\n[abc]:\n  target",
                "title\n\n- [ ] one\n- [x] two", "> quoted\n> second","> - **one**\n>   more",
                "1. one\n2. two","- parent\n  - child","<ruby>競合<rt>きょうごう</rt></ruby>",
                '<span style="font-size:13pt;font-weight:700">mixed</span>',
                '<span style="color:rgb(1,2,3">broken</span>', '<b>hello\nworld</b>',
                '<span style="color:red">missing', '<span style="color:red>open',
                "x <sub>i</sub><sup>2</sup>",'<a href="example">target</a>',
                "<i>one</i> <s>gone</s>",'<!-- hidden -->\n\nvisible']
    for mark in ("```","~~~~"):
        for payload in ("", "$", "alpha\n\nomega","<style>\ntext",grid+"| $x$ | **z** |",
                        "**open", "prefix\n\u4e2d\u6587"):
            yield mark+"lang\n"+payload+"\n"+mark
        yield mark+"lang\n\ntext"
        yield "#include <$x$$\n"+mark+"x$dsds$\n\n\n"+mark+"\n"
    for field in ("abc", "$", "$x$", "$P(A|B)$", "**z**", "**broken", "`x`", "a\\|b",
                  '<span style="font-style:italic">i</span>', '<b>open', "![alt](pic.png)", "[a](path)"):
        row=grid+"| "+field+" | 2 |"
        yield row
        yield sheet+"</style>\n\n"+row
    for broken in ("|a|b|c|", "|a|", "a|b|c", "|a|b|*", "|x|y|z|\n|x|", "|**bad|x|y|"):
        yield grid+broken+"\n|**tail**|ok|"
        yield grid+"|before|ok|\n"+broken+"\n|d|e|\n\nEND"
    for start in ("<!--", "<?xml","<script>", "<textarea>", "<![CDATA[", "<style>"):
        for owner in (grid+"| x | y |","```html\n</style>\n```", "$x$"):
            yield start+"\n\n"+owner+"\n\nEND"
    yield sheet+sheet+"</style>\n\n"+grid+"|  |  |\n|  |  |\n\n\n"+\
        sheet.replace("table-1","table-2")+"</style>\n\n"+grid+"|  |  |\n<!--guidance-table-continues-->\n\nsdsds\n| a | b |"


def multiline_and_nested():
    return [
        "[a\nb][id]\n\n[id]: u","[a][id]\n\n[id]:\n  u\n  \"Title\"","[a][one two]\n\n[one\ntwo]: u","[a][one two]\n\n[one\ntwo]:\n  u\n  \"abc\"",
        "[a](a(b)c)","[a](<file name.md>)","[a](doc.md \"title\")", "[a](bad link)", "[a](\ndoc.md)","[a][id]\n\n[id]: u\n[id]: v",
        "a **b _c_ d** e", "**abc *def***", "***abc* def**","**[a](u) and `code`**","x `gone`",
        "a\\*b\\*c","a__b__","snake_case","- [ ]","- [x] done\n  next","1. a\n   - b\n   - c\n2. d",
        "<b>one\n\ntwo</b>", "<span\nstyle='font-weight:700'>x</span>", "<style>\nfoo {\ncolor: red;\n}\n</style>\n\nEND",
        "<style>\nfoo {\n\ncolor: red;\n}\n</style>\n\nEND", "<!-- x\n\ny -->\n\nEND",
        "a `b\nc` d","a **bb\ncc** d","a _bb\ncc_ d", "*a\nb*", "> a\n> **b**","$$\na_b+*c*\n$$", "$$ a\n# abc\n$$","$$\n# abc\n$$",
        "a\\n b", "a  \nb","a\\\nb","x&amp;y", "a > 2 < 4","前**粗体**后","<ruby>競合<rt>きょうごう</rt></ruby> の",
        "x [a](b) _u_ ![img](p.png)","- [x] one\n  - [ ] two","x\n\n- a\n    - b",
        "|a|b|\n|--|--|\n| | |\n|x|y|","|a|b|\n|--|--|\n|x|y|*\n|x|y|",
        "|a|b|\n|--|--|\n|a&#x2029;b|$x$|", "|a|b|\n|--|--|\n|<pre><code class=\"language-cpp\">x&#10;y</code></pre>|g|",
        "a\n\n~~~\n~~~\n\nb", "```x$x$\n\nfoo\n```", "\\$x\\$", "#include <$x$$\n```x$dsds$\n\n\n```",
        "<span style='color:red'>a &amp; b</span>","$z$ [next](u)","<style>\na{ color:rgb(1,2 }\n</style>\n\nplain"
    ]


def combinations():
    # The same endpoint can be literal, an object or damage depending
    # on its enclosing owner. Keep the complete cross product.
    contents = [
        'x','*x*','**x**','_x_','~~x~~','`x`','[x](z)','![x](a.png)','$x$',
        '<b>x</b>','<span style="font-style:italic">x</span>',
        '<ruby>山<rt>やま</rt></ruby>','$','**x','`','<span>','[x](','x|y',
        'a_b','~~','*','~',r'\$','<img src="x">',
    ]
    wrappers = [
        '{}','p {} z','## {}','> {}','- {}','- [x] {}',
        '```py\n{}\n```','~~~\n{}\n~~~',
        '|A|B|\n|---|---|\n| {} | plain |','|A|B|\n|---|---|\n| plain | {} |',
        '**{}**','*{}*','[{}](u)','`{}`','``{}``','<u>{}</u>','<b>{}</b>',
        '<span style="color:red">{}</span>','$$\n{}\n$$','before\n{}\nafter',
    ]
    for segment in ('**a** `data` **b**', '**`data`** after', 'α **中** Ω', '**a `data` b**',
                    '***both*** x **y**', '**x <span style="font-weight:normal">`data`</span> y**',
                    '<b>x <i>y</i> z</b> suffix', 'a [**x** y](f) z', '**x** $a_b$ `plain`',
                    '<span style="font-weight:700">x <span style="font-weight:normal">y</span> z</span>'):
        for owner in ('{}', '> {}', '- {}', '|A|B|\n|---|---|\n| {} | plain |','text\n{}\nend'):
            yield owner.format(segment)
    for attr in ('font-weight:700','font-weight:700;font-style:italic','vertical-align:sub',
                 'text-decoration:underline line-through','color:red;font-weight:700'):
        yield '~~~cpp {style="'+attr+'"}\na\n\nb\n~~~\n\nplain'
        yield '|A|B|\n|---|---|\n| <pre><code class="language-cpp" style="'+attr+'">a&#10;b</code></pre> | plain |'
    for wrapper in wrappers:
        for payload in contents:
            yield wrapper.format(payload)


def neighbors():
    # Effects are observed at each glyph. Losing one of two identical
    # images or extending a face to an adjacent unit must fail as well.
    parts=['**x**','*x*','~~x~~','_x_','`x`','[x](u)','$x$','<ruby>X<rt>a</rt></ruby>',
           '<b>x</b>','<i>x</i>','<s>x</s>','<u>x</u>','<sub>x</sub>','<sup>x</sup>',
           '<span style="font-weight:700;color:red">x</span>', '<span style="font-weight:normal">x</span>',
           '![](u.png)']
    for a in parts:
        for b in parts:
            for separator in ('',' ','\n'):
                yield a+separator+b
        for context in ('** {} **','**a {} b**','<b>y {} z</b>','<strong>{}</strong>',
                        '<span style="font-weight:700">{} abc</span>',
                        '<span style="font-weight:normal">{} abc</span>',
                        '| a | b |\n|---|---|\n| **{}** | aa |'):
            yield context.format(a)


def units(s):
    data=s.encode("utf-16-le","surrogatepass")
    return [data[i]+256*data[i+1] for i in range(0,len(data),2)]


def decoded(xs):
    return bytes(y for c in xs for y in (c&255,c>>8)).decode("utf-16-le","surrogatepass")


def measure(work,cases):
    with tempfile.TemporaryDirectory() as home:
        env=dict(os.environ,HOME=home,QT_QPA_PLATFORM="offscreen",XDG_CONFIG_HOME=home,
                 XDG_CACHE_HOME=home,XDG_DATA_HOME=home)
        native=json.loads(subprocess.check_output([str(ROOT/"build/GuidanceReader")],
                          input=json.dumps(cases).encode(),env=env))
    raw="".join(" ".join(map(str,units(s)))+"\n" for s in cases)
    result=subprocess.check_output([str(work/"scancli")],input=raw,text=True).splitlines()
    if len(native)!=len(cases) or len(result)!=len(cases):
        raise RuntimeError("reader did not emit exactly one record per input")
    for s,expected,line in zip(cases,native,result,strict=True):
        summary,*events=[list(map(int,item.split())) for item in line.split(",")]
        got=dict(summary=summary,objects=[],links=[],errors=[],text=[],styles=[])
        for tag,*data in events:
            text=decoded(data)
            if tag==7: got["styles"].extend(data)
            elif tag==6: got["text"].append(text)
            elif tag==5: got["errors"].append(text)
            elif tag==4:
                if text not in got["links"]: got["links"].append(text)
            else: got["objects"].append([tag,text])
        got["text"]="\n".join(got["text"])
        yield s,expected,got


def compare(work,cases=None):
    examples=[*corpus(),*combinations(),*multiline_and_nested(),*neighbors()] if cases is None else list(cases)
    failed=0
    for s,expected,got in measure(work,examples):
        bad=[(k,x,y) for k,x,y in zip(names,expected["summary"],got["summary"],strict=True) if x!=y]
        bad.extend((k,expected[k],got[k]) for k in ("objects","links","errors","styles") if expected[k]!=got[k])
        glyphs=lambda text: text.replace("\n","")
        if glyphs(expected["text"])!=glyphs(got["text"]):
            bad.append(("text",expected["text"],got["text"]))
        if bad:
            print(repr(s),bad)
            failed+=1
    print(f"Native vs Rocq: {len(examples)-failed}/{len(examples)} matched")
    return failed


def verify(work):
    # This adapter never participates in the theorem. We use machine
    # integers only to run bounded observations after rocq check.
    import shutil
    source=ROOT/"formal"/"compare"
    for f in ("Export.v","bridge.ml"):
        shutil.copyfile(source/f,work/f)
    subprocess.run(["rocq","compile","-q","Export.v"],cwd=work,check=True)
    subprocess.run(["ocamlopt","-w","-a","-o","scancli","scan.mli","scan.ml","bridge.ml"],
                   cwd=work,check=True)
    subprocess.run(["cmake","--build",str(ROOT/"build"),"--target","GuidanceReader","--parallel","4"],
                   cwd=ROOT,check=True)
    if compare(work):
        raise RuntimeError("native and extracted observations differ")


if __name__=="__main__":
    import sys
    sys.exit(int(bool(compare(Path(sys.argv[1]).resolve()))))
