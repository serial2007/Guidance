"""Build the standalone offline feature sampler, one million UTF-16 units with LF."""
from pathlib import Path
import argparse
import shutil
from itertools import cycle

topics = [
    ("设备中断", "接收缓冲区接近水位线时，控制器发出中断。处理程序先记录状态，再唤醒等待数据的线程。", "比较中断次数与实际完成的请求数", "irq"),
    ("循环队列", "生产者在尾部写入数据，消费者从头部读取数据。两个游标跨过最后一个槽位后回到起点。", "分别检查队列已满和队列已空的边界", "ring"),
    ("批量传输", "驱动程序核对起始地址和传输长度，确认缓冲区有效后再启动 DMA。完成信号到来前，处理器可以执行其他任务。", "把准备时间与实际传输时间分开记录", "dma"),
    ("请求调度", "三个进程先后到达就绪队列。即使每个进程需要的处理器时间相同，队列中已有的长任务也会改变等待时间。", "记录一次短任务受长任务阻塞的过程", "fcfs"),
    ("缓存替换", "应用重复读取刚才访问的块，命中时无需从设备重新取数。顺序扫描大文件时，需要留意热点数据被逐出的代价。", "按访问顺序重放相邻两组块号", "cache"),
    ("文件写回", "修改后的缓冲页先留在内存中。写回完成前若有新改动，只能确认前一次提交所覆盖的版本。", "比较提交前后的字节数和行尾", "flush"),
    ("时钟与采样", "定时器按固定间隔取样，采集线程将带时间戳的记录送到处理队列。若时钟来自两个设备，先测量漂移。", "核对时钟源和采样间隔", "sample"),
    ("链路重传", "接收端暂存乱序到达的数据。连续区间补齐后，接收窗口才向前移动。重复报文不能让已确认的数据再次生效。", "检查乱序和重复传输对统计值的影响", "link"),
    ("页表与地址", "虚拟地址被拆分为页号和页内偏移。映射变化后，旧的地址转换结果需要按受影响的区间失效。", "核对跨页访问前后的逻辑位置", "page"),
    ("多路复用", "线程同时等待若干设备就绪，处理一个通道时需要为其他通道留下时间。每轮都记录仍有积压的通道数。", "观察长队列是否影响短队列的响应", "mux"),
]
readings = [
    "<ruby>今日<rt>きょう</rt></ruby>の<ruby>作業<rt>さぎょう</rt></ruby>が<ruby>終<rt>お</rt></ruby>わったら、<ruby>記録<rt>きろく</rt></ruby>を<ruby>確認<rt>かくにん</rt></ruby>します。",
    "<ruby>入力<rt>にゅうりょく</rt></ruby>された<ruby>文字<rt>もじ</rt></ruby>を<ruby>順番<rt>じゅんばん</rt></ruby>に<ruby>表示<rt>ひょうじ</rt></ruby>します。",
    "<ruby>処理<rt>しょり</rt></ruby>の<ruby>速度<rt>そくど</rt></ruby>と<ruby>正確<rt>せいかく</rt></ruby>さを<ruby>比<rt>くら</rt></ruby>べます。",
]
samples = (
    "沿当前队列向后移动到下一处同名请求。此处的重复文本用于确认查找、选区和修改范围是否一致。",
    "保留中文与 English 之间的原始空格。输入位置应紧跟最后一个字符，调整窗口宽度后再次检查左右边缘。",
    "对照上一次采样，查看缓冲区的占用曲线。先记录原始值，再记录调整后的值，避免把两轮实验合并。",
    "把相邻的两行复制到另一段，再撤销这次粘贴。原来的段落、链接和插入点都应当保留。",
    "在这一段的中间插入表格，再检查表格前后的文字。表格右侧片段以空格开头，不能因换行被吞掉。",
    "同时保留物理地址和逻辑地址，尤其注意英文缩写 DMA、CPU、I/O 与全角标点之间的间隔。",
)
def station(label):
    return r"""## 定位点 @LABEL@

在此处切换源码和正文。先勾选第二项，再在表格第一格修改公式，最后回到下方的空白行插入新表。

- [x] 保留原有空格、标点及相邻样式
- [ ] 复核事件
	- [ ] 保留原始时间顺序
	- [x] 校验记录

| 条件概率 | 行内运算 | 两段内容 |
|:---|:---:|---:|
| $$P(A|B)=\frac{P(A\cap B)}{P(B)}$$ | $x^2+y^2$ | 第一段&#x2029;第二段 |
| <ruby>水道水<rt>すいどうすい</rt></ruby> | § @LABEL@ | 字面量 \| 与 &#32;空格&#32; |
| [查看原图](media/guidance.png) | R1 &amp; R2 | **粗体**和*斜体* |

<span data-guidance-block style="text-align:justify"></span>**先来先服务（FCFS）**按进入就绪队列的顺序分配 CPU。第一列中有条件概率的竖线，右侧是多段单元格。这里保留两个空格  ABC 和全角空格　供选区与写回核对。

$$
\boxed{\displaystyle W_{\min}=\frac{2I_DL}{\mu_p C_{\mathrm{ox}}V_{\mathrm{OVP,max}}^2}}
$$

<span style="font-family:Yu Mincho;font-size:14pt;font-weight:700"><ruby>技術<rt>ぎじゅつ</rt></ruby>と<ruby>手品<rt>てじな</rt></ruby>を<ruby>比<rt>くら</rt></ruby>べる。</span>

![Guidance 界面示例|760](media/guidance.png)

左半段 保留这一处空格 与右半段。这里适合插入一张三行三列的空表，检查前后段落。

~~~~text
此处的 ## 标题、**强调**、$x$ 和表格均为代码
| A | B |
|---|---|
| 1 | 2 |
~~~
这行仍在四波浪线围栏内
~~~~

""".replace("@LABEL@",label)

def section(n):
    name, body, action, key = topics[n%len(topics)]
    v = f"{n:04d}"
    s = [f"### {v}　{name} · {key.upper()}",
         f"{body}本次使用通道 {n%16:02d}，缓冲区容量为 {2**(6+n%7)} 字节。{action}。",
         f"**记录 {v}**　{samples[n%6]} 当前记录号为 "+chr(96)+f"{key}_{v}"+chr(96)+"。",
         f"- [ ] {action}\n- [x] 记录本轮起始位置和结束位置"]
    if n%3==0:
        s.append(readings[n//3%3])
    if n%4==0:
        s.append(r"""| 编号 | 信号 | 结果 | 备注 |
|---|:---:|---:|---|
| @N@-A | $V_{OH}$ | 3.30 V | [图像](media/guidance.png) |
| @N@-B | $V_{IL}$ | 0.80 V | 低电平 \| 输入 |
| @N@-C | **完成** | 1~2，3~4 | &#32;保留两端空格&#32; |""".replace("@N@",v))
    if n%5==0:
        s.extend(["~~~cpp\n// 第 "+v+" 组，游标越过队尾后回到零\nunsigned advance(unsigned head, unsigned capacity) {\n    return (head + 1) % capacity;\n}\n~~~",
                  r"行内分式 $\frac{a+b}{c+d}$，积分 $\int_0^1 x^2\,dx$。检查上下标和文字基线。"])
    if n%7==0:
        s.extend(["1. 打开原始记录，先确认单位。\n2. 记录起止时间并求差。\n3. 复核前一条和后一条的变化。",
                  "> 相同的标题在不同章节中重复出现。选中此段后滚动，查看撤销时是否回到原处。"])
    if n%8==0:
        s += [r"$$"+"\n"+r"\sum_{i=1}^{n}i=\frac{n(n+1)}{2},\qquad \bar{T}=\frac1n\sum_{i=1}^{n}(C_i-A_i)"+"\n$$",
              '<span data-guidance-block style="text-align:right"></span>记录结束　'+v+"　右对齐的尾行"]
    if n%11==0:
        s += ['<span data-guidance-block style="text-align:center"></span>电平与状态 · '+v,
              '<span style="color:#225e98;font-weight:700">采样完成</span>　<span style="background-color:#f9e5a4;text-decoration:underline">等待复核</span>　~~已撤回~~　*保留斜体*　H<sub>2</sub>O']
    if n%37==0:
        s.append("![界面截图|560](media/guidance.png)")
    return "\n\n".join(s)+"\n\n"

def long_runs(no):
    t = "## 跨屏长表 "+no+"\n\n| 行号 | 通道 | 样本 | 说明 |\n|---:|:---:|---:|---|\n"
    t += "".join(f"| {no}-{k:04d} | {k%16} | {(7919*k)%65536} | "+(r"$\sqrt{x^2+y^2}$" if k%37==0 else "测量值已记录")+ " |\n" for k in range(1,501))
    t += "\n## 跨屏代码 "+no+"\n\n~~~python\nsamples = []\n"
    t += "".join(f"samples.append(({k}, {(k*23)%131}))  # {no} 批次\n" for k in range(420))
    t += "~~~\n\n## 跨屏清单 "+no+"\n\n"
    t += "".join(f"- [{'x' if k%3==0 else ' '}] {no}-{k:04d}　核对通道 {k%16} 的采样结果\n" for k in range(260))
    return t+"\n"

def build():
    head = "# 百万字符混排实验 · 设备调度与信号分析\n\n搜寻“定位点”可跳到三个操作区。中间一处从文件的第 500001 个字符开始。可先另存副本，再尝试连续缩放、跨屏选择、表格编辑、撤销和重新打开。\n\n"
    tail = station("C999")+"## 全文终点\n\n终点验证码 END-1000K。可从这里反向选择到开头，检查跨区复制、撤销和打印末页。\n"
    count = 0
    def fill(size, intro):
        nonlocal count
        pieces = [intro]
        remaining = size-len(intro)
        while True:
            row = section(count)
            if len(row)+80 > remaining: break
            pieces.append(row)
            count += 1
            remaining -= len(row)
        for text in cycle(samples):
            if remaining <= 135: break
            pieces.append(text+"\n\n")
            remaining -= len(text)+2
        prefix = "连续输入校验序列 "+chr(96)
        suffix = chr(96)+"\n\n"
        pieces.append(prefix+("0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"*4)[:remaining-len(prefix)-len(suffix)]+suffix)
        return "".join(pieces)
    return fill(500000,head+station("A001")+long_runs("A"))+fill(500000-len(tail),station("B500")+long_runs("B"))+tail

if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("out",type=Path)
    out=cli.parse_args().out
    media=out/"media"
    media.mkdir(exist_ok=True,parents=True)
    shutil.copyfile(Path(__file__).resolve().parents[1]/"resources"/"screenshot.png",media/"guidance.png")
    data=build().encode("utf-8")
    (out/"Mixed-1000k.md").write_bytes(data)
    print(out,len(data))
