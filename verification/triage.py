"""Post-process a kernel-generated frontier. This module does not participate
in generating the program, proof terms, residuals, or their identifiers."""
from collections import Counter, defaultdict, deque
import gzip
import hashlib
import json
from pathlib import Path
import re
import subprocess


def split_first(term):
    if not term.startswith("("):
        return term.split(" ", 1)
    depth = 0
    for i, c in enumerate(term):
        if c == "(":
            depth += 1
        elif c == ")":
            depth -= 1
            if not depth:
                return term[1:i], term[i+1:].strip()
    raise ValueError("Unbalanced Rocq formula")


def peel(term):
    guards = []
    while term.startswith("restricted "):
        guard, term = split_first(term[len("restricted "):])
        guards.append(guard)
        if term.startswith("("):
            inside, tail = split_first(term)
            if not tail:
                term = inside
    return guards, term


def symbols(names):
    distinct = sorted(set(names))
    lines = subprocess.check_output(["llvm-cxxfilt"], input="\n".join(distinct)+"\n",
                                    text=True).splitlines()
    return dict(zip(distinct, lines, strict=True))


def analyze_paths(report, graph):
    """Independent side analysis. An asymmetric read nominates a review site,
    never a witness. No assumption about a missing or dynamic property."""
    edges = defaultdict(list)
    access = defaultdict(list)
    symbols_ = set()
    blocked={x["pc"]:x for x in json.loads((report/"boundaries.json").read_text())}
    owners={}
    resolutions=defaultdict(list)
    with gzip.open(report/"ir.jsonl.gz", "rt") as stream:
        for record in stream:
            row = json.loads(record)
            if "function" in row:
                fn = row["function"]
            if row.get("op"):
                pc=row["pc"]
                if row["reduction"]["op"]=="suspend":
                    if pc not in blocked or blocked[pc]["reason"]!=row["reduction"]["reason"]:
                        raise ValueError(f"Missing or inconsistent suspension at {pc}")
                    owners[pc]=fn
                if row.get("mode")=="indirect":
                    resolutions[fn].append(pc)
            if row.get("mode") == "direct":
                edges[fn].append((row["pc"], row["target"]))
            elif row.get("mode") == "qt" and row["args"] and "int" in row["args"][-1]:
                # A declared const accessor with a literal integer key.
                symbols_.add(row["callee"])
                access[fn].append(row)
    names = symbols(symbols_)
    def route(at):
        start, = [r["target"] for r in graph["cuts"] if r["pc"] == at]
        work = deque([start])
        path = {start: [at]}
        keys = defaultdict(list)
        while work:
            fn = work.popleft()
            for row in access[fn]:
                name = names[row["callee"]]
                if not re.fullmatch(r"QTextFormat::\w*[Pp]roperty\(int\) const", name):
                    continue
                keys[int(row["args"][-1]["int"])].append(
                    dict(access=name, location=row["location"], path=path[fn]+[row["pc"]]))
            for pc, target in edges[fn]:
                if target not in path:
                    path[target] = path[fn]+[pc]
                    work.append(target)
        return dict(keys),path
    if set(owners)!=set(blocked):
        raise ValueError("Stale instruction suspension index")
    handoff = graph["handoff"]
    stages={role:route(at) for role,at in handoff.items() if isinstance(at,int)}
    contexts=[]
    for pc,fn in sorted(owners.items()):
        paths={role:path[fn]+[pc] for role,(_,path) in stages.items() if fn in path}
        contexts.append(dict(pc=pc,paths=paths))
    # Keep all sites outside the direct closure. Dynamic dispatch is open.
    direct={}
    for role,(_,path) in stages.items():
        hits=[blocked[x["pc"]] for x in contexts if role in x["paths"]]
        direct[role]=dict(root=handoff[role],functions=len(path),stops=len(hits),
            by_opcode=dict(sorted(Counter(x["op"] for x in hits).items())),
            indirect=sorted(pc for f in path for pc in resolutions[f]))
    enc=stages["encode"][0]
    cmp=stages["comparison"][0]
    return (dict(encoder=enc,comparator=cmp,unmatched=sorted(enc.keys()-cmp.keys())),
        dict(total=len(blocked),outside=sum(not r["paths"] for r in contexts),
             stages=direct,locations=contexts))


def inventory(graph):
    cuts = graph["cuts"]
    pcs = [x["pc"] for x in cuts]
    names = symbols(x["callee"] for x in cuts if x.get("callee"))
    roles = {n: k for k, n in graph["handoff"].items() if isinstance(n, int)}
    def report_cut(j):
        if j == 0:
            return "进入驱动", 2, 0
        c = cuts[j-1]
        name = names.get(c.get("callee"), c["op"]).split("(", 1)[0]
        stage = roles.get(c["pc"])
        if stage:
            return name, 1, c["pc"]
        # Classification only. Even cleanup errors remain in the inventory.
        return name, 3 if j > pcs.index(graph["handoff"]["comparison"])+1 else 2, c["pc"]
    branch = {s["site"]["pc"]: s["site"] for s in graph["substitutions"]}
    def classify(term, guards):
        if term.startswith("atRank "):
            rank = int(re.search(r"physical (\d+) = true$", term)[1])
            name, risk, pc = report_cut(rank)
            return risk, "执行分叉", "核对指令、分支值、实参和应答，区间始于 "+name, pc
        if term.startswith("present (segment "):
            dest = int(re.match(r"present \(segment image (\d+)", term)[1])
            name, risk, pc = report_cut(pcs.index(dest))
            return risk, "正常续点", f"{name} 到达 PC {dest}", pc
        if term.startswith("definedBit "):
            pc = int(re.search(r"decision image (\d+)", term)[1])
            return 2, "条件求值", "比较分支具有确定值", pc
        if term.startswith("runExpr "):
            if "->" in term:
                return 0, "误接受", "比较返回真足以推出被比较的两个对象相等", graph["handoff"]["comparison"]
            if "valueOf false" in term:
                pc = int(re.search(r"decision image (\d+)", guards[-1])[1])
                return 1, "比较拒绝", "排除进入常量拒绝的路径", pc
            pc = int(re.search(r"readAtPC (\d+)", term)[1])
            return 1, "比较拒绝", "实际比较返回值为真", pc
        if term.startswith("Some original ="):
            return 0, "输入保真", "原始内容与比较器左操作数一致", graph["handoff"]["freeze"]
        if term.startswith("Some (let"):
            return 0, "解码保真", "比较器右操作数与解码后观测一致", graph["handoff"]["decode"]
        if term.startswith("bindValue wire_dec "):
            return 1, "传输", "编码出口和解码入口的实际载荷一致", graph["handoff"]["encode"]
        if term.startswith("bindValue dec "):
            if "(Some original)" in term:
                return 0, "输入绑定", "上下文原值对应原生编码入口对象", graph["handoff"]["encode"]
            return 1, "输入观测", "原生入口对象与独立快照一致", graph["handoff"]["encode"]
        if term.startswith("binds "):
            role = "encode" if "writer abi" in term else "decode"
            what = "文档" if "documentArgument" in term else "载荷"
            where = "编码器" if role == "encode" else "解码器"
            return 1, "地址绑定", f"{where}{what}的地址、时间及调用身份匹配", graph["handoff"][role]
        mapping = {
            "present (readBinding ": (1, "比较输入", "两个比较实参可独立读取", "comparison"),
            "present (finish ": (2, "驱动退出", "消耗全部事件后存在最终返回", None),
            "sameBit ": (1, "控制语义", "驱动返回值与编译图推导的比较表达式一致", "comparison"),
            "matchInput ": (0, "输入保真", "重放读取的输入与上下文原值一致", "freeze"),
            "present (output ": (1, "解码出口", "重放后确实存在解码对象", "decode"),
            "exitCoordinate ": (1, "出口绑定", "重放坐标和原生返回对象的坐标一致", "decode"),
            "native ": (1, "出口观测", "按坐标回读的内容与独立观测一致", "decode"),
            "unpack ": (0, "输出保真", "独立观测与原生对象存储中的结果一致", "decode"),
            "negb (interrupted ": (2, "采集完整性", "采集没有中断", None),
        }
        for match, (priority, kind, text, role) in mapping.items():
            if term.startswith(match):
                return priority, kind, text, graph["handoff"][role] if role else None
        raise ValueError("An unclassified residual needs review: "+term[:100])
    items = []
    for row in graph["members"]:
        guards, term = peel(row["formula"])
        priority, kind, meaning, pc = classify(term, guards)
        where = next((c for c in cuts if c["pc"] == pc), branch.get(pc, {}))
        items.append(dict(index=row["index"], priority="P"+str(priority), kind=kind,
                          meaning=meaning, pc=pc, location=where.get("location", ""),
                          guards=len(guards), leaf=term,
                          sha256=hashlib.sha256(row["formula"].encode()).hexdigest()))
    if len(items) != len({item["index"] for item in items}):
        raise ValueError("Aliased proof members")
    return sorted(items, key=lambda x:(x["priority"], x["index"]))


def build(report):
    graph = json.loads((report/"G.json").read_text())
    items = inventory(graph)
    properties,paths=analyze_paths(report,graph)
    return dict(frontier=hashlib.sha256((report/"G.json").read_bytes()).hexdigest(),
                closure=graph["caller_closure"],count=len(items), priorities=dict(Counter(x["priority"] for x in items)),
                members=items, properties=properties, suspensions=paths)


def markdown(summary):
    props = summary["properties"]
    lines = ["# 编解码模型的剩余义务清单", "",
             f"本构建的模型内有 {summary['count']} 项未消去的命题。"+ "，".join(
                 f"{k} 有 {n} 项" for k,n in summary["priorities"].items())+"。",
             "", "范围为提取映像中有限的 ABI 轨迹。每项可对应任意多次调用。编号及路径条件来自 G.json，"
             "下表按潜在影响排序，未用发生频率或测试结果估计概率。", "",
             "P0 涉及内容不一致仍有可能被接受。P1 涉及结构拒绝、关键阶段分叉或对象错绑。"
             "P2 涉及观测和准备过程。P3 涉及比较后清理。级别由审查规则指定，不改变证明。"
             "PC 以本次构建为准。分支位置取决定该路径的比较指令。", "",
             f"总入口取实际 fileVersion 版本并调用 render。{summary['closure']['total']} 处生产调用中，"
             f"{summary['closure']['forward']} 处在入口调用图中，其余由公共写入器的调用方反向纳入。"
             "进入映像不自动证明上游界面操作已传递正确的实际区间。Clang/LLVM 对有定义行为的编译保真、Qt 模型成立、Qt、C/C++ 库函数及 TeX 展开与渲染满足各自接口契约以及保存重开的载荷传输均作为外部公理。", "",
             f"G.json 的 SHA-256 为 `{summary['frontier']}`。", "",
             "| G 编号 | 级别 | 义务 | PC | 需满足的条件 |", "|---:|:---:|---|---:|---|"]
    for row in summary["members"]:
        label = str(row["pc"]) if row["pc"] is not None else "—"
        lines.append(f"| {row['index']} | {row['priority']} | {row['kind']} | {label} | {row['meaning']} |")
    paths=summary["suspensions"]
    lines+=["","## 指令翻译中断位置","","按 SSA 实际直接调用给出每阶段到中断位置的一条最短调用链，见 triage.json 中的 suspensions。"
            "同一位置可经多条路径进入。阶段之间可能重叠。这里不判定分支可达性，也不把调用图计入 G。",
            "",f"共 {paths['total']} 处，其中 {paths['outside']} 处没有从这些阶段出发的直接调用链。间接调用、回调和其他入口仍需单独处理。",
            "","| 阶段 | 起点 PC | 直接调用范围的中断位置 | 间接调用位置 |","|---|---:|---:|---:|"]
    for name,phase in paths["stages"].items():
        lines.append(f"| {name} | {phase['root']} | {phase['stops']} | {len(phase['indirect'])} |")
    lines += ["","## 比较器充分性的复核线索","",
              f"提取图中编码端直接调用闭包读取 {len(props['encoder'])} 个常量属性键，比较端读取 "
              f"{len(props['comparator'])} 个。只出现在编码端的有 {len(props['unmatched'])} 个。"
              "这里只分析 QTextFormat 的 const 属性读取和常量键。派生属性、动态键和间接调用另计，一处读取也不能证明覆盖全部使用场景。",
              "", "| 属性键 | 编码读取位置 | 调用链 PC |", "|---:|---|---|"]
    for key in props["unmatched"]:
        evidence = props["encoder"][key][0]
        path = " → ".join(map(str, evidence["path"]))
        lines.append(f"| {key} | {evidence['location']} | {path} |")
    return "\n".join(lines)+"\n"


def publish(report):
    data = build(report)
    (report/"triage.json").write_text(json.dumps(data,ensure_ascii=False,indent=1)+"\n")
    (report/"Gaps.md").write_text(markdown(data))
    return data["priorities"]


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report",type=Path)
    args = parser.parse_args()
    print(markdown(build(args.report)),end="")
