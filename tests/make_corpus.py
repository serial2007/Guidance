#!/usr/bin/env python3
import os, sys, glob, re, textwrap
out = sys.argv[1] if len(sys.argv) > 1 else 'build/tmp/corpus'
os.makedirs(out, exist_ok=True)

def write(name, text):
    with open(os.path.join(out, name), 'w', encoding='utf-8') as f: f.write(text)

mixed = r'''# 混合排版与可读性测试

本段用于检查中文、English、数字 12345.678、标点符号（，。；：！？）以及行内公式 $V_{OH} \ge V_{OH(\min)}$、$V_{IL}$、$V_{IH}$、$0.7V_{CC}$ 与 $n = 0.9 \cdot \min(K_F, 2.5K_M)$ 的基线对齐和行距。长段落应当自然换行，左右留白稳定，首行不越界，行尾不裁切，中文标点不悬挂到页面外。重复文本：操作系统通过进程、线程、虚拟内存与文件系统管理硬件资源，应用软件通过系统调用获得服务。

## 标题与段落间距

### 三级标题

正文段落一。正文段落二。包含行内代码 `int main() { return 0; }` 以及 `均为低有效`，用来检查行内代码的中文宽度是否恰好等于两个英文等宽字符宽度，行高是否与等宽字体一致。

- 无序列表项 A，含英文 mixed text 与公式 $x^2+y^2=z^2$
- 无序列表项 B，包含 `inline_code` 与标点，检查换行缩进
- 无序列表项 C，长文本：The quick brown fox jumps over the lazy dog 0123456789 repeated to verify wrapping without clipping.

1. 有序列表第一项，说明测试覆盖范围
2. 有序列表第二项，包含 $V_{IL}$ 与 $V_{IH}$
3. 有序列表第三项

- [ ] 未完成任务：检查标题前后距离
- [x] 已完成任务：检查代码块前后距离

> 引用段落：用于检查引用块缩进、换行和行距。引用中的中文与 English 混排是否保持清晰可读。

| 项目 | 说明 | 数值 |
|---|---|---|
| 输入阈值 | 高电平输入阈值 | $V_{IH}$ |
| 输出阈值 | 低电平输出阈值 | $V_{OL}$ |
| 比例 | 电源比例 | $0.7V_{CC}$ |

```verilog
module cd74hc670 (
    input  D0, D1, D2, D3,
    input  WA0, WA1, RA0, RA1,
    input  WE, RE,             // 均为低有效
    output Q0, Q1, Q2, Q3
);
    always @(*) begin
        if (!WE)
            mem[waddr] = din;  // WE=0 时透明写入
        // WE=1 时保持
    end
    wire [3:0] din = {D3, D2, D1, D0};
endmodule
```

```vhdl
library ieee;
use ieee.std_logic_1164.all;
entity top is
  port(clk : in std_logic; q : out std_logic);
end entity;
architecture rtl of top is
begin
  -- 中文注释：时钟上升沿触发
  process(clk) begin
    if rising_edge(clk) then q <= '1'; end if;
  end process;
end architecture;
```

```bash
#!/bin/bash
# 构建脚本注释：检查 shell 高亮
for f in src/*.c; do
  echo "processing ${f}" && cc -O2 "$f" -o "${f%.c}.out"
done
```

```python
def 计算(x: int) -> int:
    """中文文档字符串：检查 Python 高亮与中文宽度"""
    return x * 2 + 1
```

$$
n = 0.9 \cdot \min(K_F, 2.5K_M)
$$

公式块之后应自动留出垂直距离，代码块之后也应自动留出垂直距离。

## 二级标题再次出现

段落包含 **粗体**、*斜体*、~~删除线~~、<u>下划线</u>、[链接](https://example.com) 和 `代码`。重复以增加长度：离线词典与日记软件需要稳定保存富文本、Markdown 源码、公式几何、表格列宽与字体设置，所有操作切换后内容仍应可读且不重叠不裁切。
'''
# Repeat mixed to make a larger readability sample (different headings keep structure)
write('01-mixed-zh-en.md', mixed + '\n\n' + mixed.replace('# ', '## ').replace('## ', '### '))

formula_text = []
samples = [
    '输出满足 $V_{OH} \\ge V_{OH(\\min)}$ 的最大输入为 $V_{IL}$，输出满足 $V_{OL} \\le V_{OL(\\max)}$ 的最小输入为 $V_{IH}$。',
    '阈值比例 $0.7V_{CC}$ 与 $0.3V_{CC}$ 均应与左侧文字基线对齐，字体比例不得被纵向拉伸或压缩。',
    '新生个体数量 $n = 0.9 \\cdot \\min(K_F, 2.5K_M)$ 用于检查较高公式与周围中文的对齐。',
    '嵌套公式 $\\frac{a+b}{c+d} + \\sqrt{x^2+y^2}$ 与行内变量 $\\alpha,\\beta,\\gamma$。',
    '欧姆定律 $V = IR$，功率 $P = VI = I^2R = \\frac{V^2}{R}$。',
    '逻辑表达式 $Y = \\overline{A \\cdot B} + C \\oplus D$。',
    """$$
\\int_0^1 x^2 \\, dx = \\frac{1}{3}, \\qquad \\sum_{k=1}^{n} k = \\frac{n(n+1)}{2}
$$""",
]
for i in range(4):
    for para in samples:
        formula_text.append(para)
    formula_text.append('\n## 公式分组 ' + str(i+1) + '\n')
    formula_text.append('段落阅读测试：' + ('包含中英文 mixed text、数字 123 和公式 $x_{' + str(i+1) + '}$。' * 6))
write('02-formulas-heavy.md', '# 公式密集文本\n\n' + '\n\n'.join(formula_text))

# Real code from repo wrapped as fenced blocks; collect enough lines
code_sources = ['document/markdown.h', 'editor/formatting.h', 'document/document.h',
                'document/formula.h', 'app/tree.h', 'app/main.cpp', 'editor/office.h']
parts = ['# 代码文本语料\n']
for src in code_sources:
    p = os.path.join('src', src)
    text = open(p, 'r', encoding='utf-8', errors='replace').read()
    # chunk to keep docs moderate and fence longer than any backticks inside
    for idx in range(0, min(len(text), 24000), 12000):
        chunk = text[idx:idx+12000]
        max_run = max([len(m.group(0)) for m in re.finditer(r'`+', chunk)] or [0])
        fence = '`' * max(4, max_run + 1)
        parts.append('\n## ' + src + f' 片段 {idx//12000+1}\n\n' + fence + 'cpp\n' + chunk.rstrip() + '\n' + fence + '\n')
write('03-repo-code.md', ''.join(parts))

# System license / documentation prose (safe public text)
prose = ['# 真实英文文本语料\n']
licenses = sorted(glob.glob('/usr/share/common-licenses/*'))
for p in licenses[:8]:
    if not os.path.isfile(p): continue
    try: t = open(p, 'r', encoding='utf-8', errors='ignore').read(7000)
    except Exception: continue
    lines = [ln.strip() for ln in t.splitlines() if ln.strip()]
    if not lines: continue
    paras = []
    cur = []
    for ln in lines[:220]:
        cur.append(ln)
        if len(' '.join(cur)) > 240:
            paras.append(' '.join(cur)); cur = []
    if cur: paras.append(' '.join(cur))
    prose.append('\n## ' + os.path.basename(p) + '\n\n' + '\n\n'.join(paras) + '\n')
# Fallback synthetic English prose guarantees a large prose corpus even on
# minimal systems without /usr/share/common-licenses.
if len(''.join(prose)) < 20000:
    base = ("The quick brown fox jumps over the lazy dog while the operating system "
            "schedules processes, manages virtual memory, and isolates address spaces. "
            "A reliable document editor must preserve readable line height, consistent "
            "spacing, crisp formulas, and stable layout across every editing operation. ")
    for i in range(1, 121):
        prose.append(f"\n## Synthetic passage {i}\n\n" + (base * 6) + f" Passage {i}.\n")
write('04-english-prose.md', ''.join(prose)[:90000])

# Paragraphs from Debian copyright files if present
copyrights = sorted(glob.glob('/usr/share/doc/*/copyright'))
extra = ['# 文档版权文本语料\n']
count = 0
for p in copyrights:
    try:
        if os.path.getsize(p) > 80000 or os.path.getsize(p) < 500: continue
        t = open(p, 'r', encoding='utf-8', errors='ignore').read()
    except Exception: continue
    if not t.isascii() or not re.search(r'[A-Za-z]{4,}\s+[A-Za-z]{4,}', t): continue
    paragraphs = [par.strip() for par in re.split(r'\n\s*\n', t) if par.strip()]
    if not paragraphs: continue
    extra.append('\n## ' + os.path.basename(os.path.dirname(p)) + '\n\n' + '\n\n'.join(paragraphs[:15])[:5000] + '\n')
    count += 1
    if count >= 6: break
write('05-doc-prose.md', ''.join(extra)[:60000])

# Always exercise a long source with short code lines and literal dollars.
lines = ['# 长文本粘贴\n']
for i in range(30):
    lines.append(f'## 第 {i+1} 节\n\n' + '中英文混排 Example 2027-1-3，段落折行与缩放。' * 8 +
                 '\n\n```text\n' + '\n'.join(f'$t{j}～$t7：8～15' for j in range(8)) + '\n```\n')
write('06-long-paste.md', '\n'.join(lines))
for cand in ['build/tests/long-ai-paste.md']:
    if os.path.isfile(cand):
        try:
            t = open(cand, 'r', encoding='utf-8', errors='ignore').read()
            if t.strip(): write('07-long-paste.md', t)
        except Exception: pass
print('corpus files:', len(os.listdir(out)), 'bytes:', sum(os.path.getsize(os.path.join(out,f)) for f in os.listdir(out)))
