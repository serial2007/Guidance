#!/usr/bin/env python3
"""Derive the residual round-trip obligations from a production build."""
import argparse
from collections import Counter, defaultdict
import csv
import fcntl
import hashlib
import json
import os
from pathlib import Path
import resource
import shlex
import shutil
import subprocess
import sys
import tempfile

import ir
from generate import generate

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream,"sha256").hexdigest()


def dump(path, contents):
    temp = path.with_name(path.name+".tmp")
    temp.write_text(json.dumps(contents,ensure_ascii=False,indent=2)+"\n")
    temp.replace(path)


def output(*args, cwd=ROOT):
    return subprocess.check_output(args,cwd=cwd,text=True).strip()


def run(cmd, cwd, path, append=False):
    with path.open("ab" if append else "wb") as log:
        result = subprocess.run(cmd,cwd=cwd,stdout=log,stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(f"{cmd[0]} exited {result.returncode}; see {path}\n" +
                           path.read_text(errors="replace")[-1800:])


def inputs():
    # Independent of git-tracked status. The generated moc sources are
    # included separately once CMake has actually produced them.
    sources = [ROOT/"CMakeLists.txt"]
    for d in (ROOT/"src", ROOT/"cmake", ROOT/"third_party/qmarkdowntextedit", HERE):
        sources.extend(p for p in d.rglob("*") if p.is_file() and "__pycache__" not in p.parts)
    return {p.relative_to(ROOT).as_posix():digest(p) for p in sorted(sources)}


def check_rocq(report):
    for src in ("SSA.v","Composition.v","Locality.v"):
        shutil.copyfile(HERE/src,report/src)
    for src in ("SSA.v","Composition.v","Locality.v","NativeCodec.v"):
        run(["rocq","compile","-q",src], report,report/"compile.log",src!="SSA.v")
    run(["rocq","check","-silent","-o","NativeCodec"],report,report/"kernel.log")
    summary = [s.strip() for s in (report/"kernel.log").read_text().splitlines() if s.strip()]
    expected = ["* Theory: Set is predicative", "* Theory: Rewrite rules are not allowed",
                "* Axioms: <none>", "* Constants/Inductives relying on type-in-type: <none>",
                "* Constants/Inductives relying on unsafe (co)fixpoints: <none>",
                "* Inductives whose positivity is assumed: <none>",
                "* Inductives relying on indices not mattering:"]
    if (summary[:1]!=["CONTEXT SUMMARY"] or summary[2:9]!=expected or
            sorted(summary[9:])!=["Corelib.Init.Datatypes.eq_true","Corelib.Init.Logic.eq"]):
        raise RuntimeError("Unexpected trusted context. Inspect kernel.log before accepting this result.")
    for pattern in ("*.glob","*.vo",".*.aux"):
        for path in report.glob(pattern):
            path.unlink()


def graph(program, links, report):
    edges=defaultdict(set)
    counts=Counter()
    with links.open() as rows:
        for call in csv.DictReader(rows,delimiter="\t",quoting=csv.QUOTE_NONE):
            counts[call["kind"]]+=1
            if call["kind"]=="direct":
                edges[call["caller"]].add(call["callee"])
    frontier=[program[k]["symbol"] for k in ("encode","decode")]
    visited=set(frontier)
    while frontier:
        for other in edges[frontier.pop()]:
            if other not in visited:
                visited.add(other)
                frontier.append(other)
    reachable=Counter()
    with links.open() as rows, (report/"boundaries.tsv").open("w") as out:
        data=csv.DictReader(rows,delimiter="\t",quoting=csv.QUOTE_NONE)
        writer=csv.DictWriter(out,fieldnames=data.fieldnames,delimiter="\t",lineterminator="\n")
        writer.writeheader()
        for call in data:
            if call["caller"] in visited:
                reachable[call["kind"]]+=1
                if call["kind"]!="direct":
                    writer.writerow(call)
    return dict(definitions=program["definitions"],all_calls=counts,
                direct_closure=len(visited),calls_in_closure=reachable)


def report_text(report,info,gaps):
    text = ["# Guidance 编解码推导", "",
            "**控制流覆盖定理已核验。产品往返正确性仍未证明。**","",
            f"生产目标有 {info['units']} 个编译单元。两个入口共 {info['blocks']} 个基本块、"
            f"{info['instructions']} 条指令。其中 {info['opaque']} 处保留为参数化操作。",
            "", "## 未消去的证明义务","",
            "| 编号 | 必须证明的性质 | 编译器位置 |", "|---|---|---|"]
    describe={"ProducerDomain":"每个输入都能正常编码，没有异常终止",
              "ReaderDomain":"该处产生的每份源码均可正常解码，没有异常终止",
              "Fibre":"每份可达源码只对应一个输入，读回结果也能编码为该源码"}
    for i,gap in enumerate(gaps):
        source=gap.get("source") or gap.get("symbol","")
        text.append(f"| {i+1} | {describe[gap['kind']]} | {gap['side']} "
                    f"{gap['block']} / {gap.get('offset',0)} `{source}` |")
    text += ["","位置标记来自控制流中最后一次可能直接接触输出参数的指令，只用于归组，不能定位故障原因。",
             "参数化操作、外部实现、初始化和最终观察仍须与真实执行建立精化关系。不能把本清单解释为整个应用的错误上界。",""]
    (report/"REPORT.md").write_text("\n".join(text))


def derive(build, jobs, folder):
    before=inputs()
    config=shutil.which("llvm-config")
    if not config:
        raise RuntimeError("llvm-config missing")
    tools=Path(output(config,"--bindir"))
    clang=tools/"clang++"
    print("1/5  Configuring and compiling the production target",flush=True)
    run(["cmake","-S",ROOT,"-B",build,"-G","Ninja","-DCMAKE_BUILD_TYPE=Release",
         "-DGUIDANCE_BUILD_TESTS=OFF",f"-DCMAKE_CXX_COMPILER={clang}"],ROOT,build/"configure.log")
    run(["cmake","--build",build,"--target","Guidance","--parallel",str(jobs)],ROOT,build/"production.log")
    report=folder/"report"
    report.mkdir()
    targets=ir.commands(build)
    sources={str(path):digest(path) for path,_ in targets}
    print("2/5  Capturing Clang input for each translation unit",flush=True)
    units=ir.emit(build,folder/"units",jobs)
    shutil.copyfile(folder/"units/units.json",report/"units.json")
    if len(units)!=len(targets):
        raise RuntimeError("Translation unit inventory changed")
    print("3/5  Linking and lifting the two compiler endpoints",flush=True)
    run([tools/"llvm-link",*[folder/"units"/(u["unit"]+".bc") for u in units],
         "-o",folder/"module.bc"],build,folder/"link.log")
    run([tools/"opt","-passes=function(mem2reg)",folder/"module.bc","-o",folder/"ssa.bc"],
        build,folder/"promote.log")
    compile_flags=shlex.split(output(config,"--cxxflags"))
    libraries=shlex.split(output(config,"--ldflags","--libs","core","bitreader","analysis","--system-libs"))
    run([clang,*compile_flags,"-O2",HERE/"lower.cpp","-o",folder/"lower",*libraries],
        build,folder/"lower-build.log")
    with (report/"program.json").open("w") as sink:
        subprocess.run([folder/"lower",folder/"ssa.bc",folder/"calls.tsv",
                        "Markdown::write","Markdown::read"],stdout=sink,cwd=build,check=True)
    program=json.loads((report/"program.json").read_text())
    statistics=graph(program,folder/"calls.tsv",report)
    print("4/5  Computing a control-flow fixed point and specializing the proof",flush=True)
    residuals,opaque=generate(program,report)
    print("5/5  Checking the generated proof with the independent Rocq kernel",flush=True)
    check_rocq(report)
    if before!=inputs() or ir.commands(build)!=targets or any(digest(Path(k))!=v for k,v in sources.items()):
        raise RuntimeError("Inputs changed during verification. The new proof cannot be published.")
    blocks=[b for role in ("encode","decode") for b in program[role]["blocks"]]
    summary=dict(units=len(units),blocks=len(blocks),
                 instructions=sum(len(b["instructions"]) for b in blocks),
                 open_obligations=len(residuals),opaque=len(opaque),graph=statistics,
                 coverage="kernel-checked for the extracted parametric model",
                 application_correctness="open")
    report_text(report,summary,residuals)
    dump(report/"manifest.json",dict(inputs=before,translation_units=sources,summary=summary,
        llvm=output(config,"--version"),rocq=output("rocq","--version"),
        linked_ir=digest(folder/"ssa.bc"),
        outputs={p.name:digest(p) for p in report.iterdir() if p.is_file()}))
    return summary


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build",type=Path,default=ROOT/"build/verification")
    parser.add_argument("--jobs",type=int,default=min(os.cpu_count() or 1,3))
    parser.add_argument("--require-closed",action="store_true",
                        help="reject remaining semantic obligations, even with a valid coverage proof")
    args=parser.parse_args()
    build=args.build.resolve()
    if args.jobs<1 or build in (ROOT,HERE) or HERE in build.parents:
        parser.error("Use a dedicated build directory and a positive job count")
    build.mkdir(parents=True,exist_ok=True)
    soft,hard=resource.getrlimit(resource.RLIMIT_STACK)
    if soft!=resource.RLIM_INFINITY:
        goal=max(soft,128*1024*1024)
        resource.setrlimit(resource.RLIMIT_STACK,(goal if hard==resource.RLIM_INFINITY else min(hard,goal),hard))
    with (build/".verify.lock").open("a") as lock:
        fcntl.flock(lock,fcntl.LOCK_EX | fcntl.LOCK_NB)
        run_dir=Path(tempfile.mkdtemp(prefix="capture-",dir=build))
        state=build/"verification.json"
        dump(state,dict(status="running",directory=str(run_dir)))
        try:
            summary=derive(build,args.jobs,run_dir)
            path=build/"report"
            if path.exists():
                path.rename(run_dir/"previous")
            (run_dir/"report").rename(path)
            dump(state,dict(status="derived",**summary))
        except BaseException:
            dump(state,dict(status="incomplete",directory=str(run_dir)))
            raise
        shutil.rmtree(run_dir)
        print(f"Coverage checked. {summary['open_obligations']} open obligations, "
              f"{summary['opaque']} parameterized instructions. Report: {path/'REPORT.md'}")
        if args.require_closed and (summary["open_obligations"] or summary["opaque"]):
            return 2
    return 0


if __name__=="__main__":
    sys.exit(main())
