#!/usr/bin/env python3
"""Derive the residual round-trip obligations from a production build."""
import argparse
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

import frontier
import ir
import native
import production
import qt
from generate import translate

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
    modules=["Code","Memory","Semantics","Contracts","Derivation","Frontier","Replay","Correspondence","NativeTrace","Boundary","Capture","PacketVerdict","Emission","Forwarding","NativeCodec","Generated"]
    for module in modules:
        src=module+".v"
        if module not in ("NativeCodec","Generated"):
            shutil.copyfile(HERE/src,report/src)
        run(["rocq","compile","-q",src],report,report/"compile.log",module!="Code")
    run(["rocq","check","-silent","-o","Corelib.Strings.PrimString",
         "Corelib.Numbers.Cyclic.Int63.PrimInt63"],report,report/"corelib.log")
    run(["rocq","check","-silent","-o","Generated"],report,report/"kernel.log")
    def context(path):
        return sorted(s.strip() for s in path.read_text().splitlines() if s.strip())
    baseline=context(report/"corelib.log")
    if "CONTEXT SUMMARY" not in baseline or context(report/"kernel.log")!=baseline:
        raise RuntimeError("Trusted context differs from Corelib primitives. Inspect kernel.log.")
    for pattern in ("*.glob","*.vo",".*.aux"):
        for path in report.glob(pattern):
            path.unlink()
    return [m+".v" for m in modules]


def report_text(report,info):
    text=["# Guidance 编解码指令推导","",
          f"**本次生成 {info['residuals']} 个剩余子命题。产品往返等式仍未证明。**","",
          "units.json 记录同一次生产编译的目标文件和两阶段位码。prerequisites.json 记录未参与链接的构建依赖。"
          "erasure.json 记录对观测位码的独立回读和移除探针后的模块比较。",
          "G.json 保存内核归约出的公式、编译器来源和分支。Generated.v 中 fixed 核对成员固定性，"
          "closes 用全部成员推出等式，cover_all 从原生接口轨迹的输入或输出偏差构造编号、成员证明和违反证明。"
          "closes 同时证明模型的返回与接口结果。trace_coverage 核对指令位置及条件操作数，并定位首次偏离。保存、重开在传输层视为恒等。","",
          f"本次捕获 {info['units']} 个应用编译单元、{info['qt_units']} 个 Qt 编译单元及 "
          f"{info['runtime_units']} 个运行库编译单元。",
          f"Qt 按外部定理处理。{info['qt_functions']} 个函数对应 {info['operations'].get('qt',0)} 个调用位置。"
          "调用方须证明参数有效、契约可满足，并覆盖每种允许的正常和异常结果。详见 qt-contracts.json。",
          f"从编解码入口和可见虚表提取 {info['functions']} 个函数、{info['instructions']} 条指令，"
          f"其中 {info['suspended']} 处在翻译时停止。静态位置数不代表可达缺口数。","",
          "Capture.v 对原生记录进行配对和分段。capture_closes 证明所有义务成立时记录配对完整、指令和控制操作数吻合、观测出口等于输入。"
          "packetViolation 对任意补全给出失败成员。它不把记录缺失作为产品错误。","",
          "NativeCodec.v 的 entry_goal 要求入口实际返回真。coverage 将它分解到每个可达状态，"
          "检查返回位、缺失的指令解释及非前向转移中同址重访的终止性。指令按实际地址代入 obligations。locate 从返回假推导出一处失败义务。"
          "这些定理没有提供满足全部义务的证明。","",
          "ir.jsonl.gz 按 pc 保留指令、实参、目标和降级结果。boundaries.json 列出翻译阻塞。"
          "endpoints.json 仅用于核对旧位置，不参与证明。动态地址未解析、缺失内存、异常或无效操作也会中断推导。",""]
    text.extend(["定理量化有限 ABI 状态轨迹。仍需验证实际进程与 ABI 轨迹的对应、编译和转换保真、线程干扰、外部实现、"
                 "比较期间原文不变以及比较器对文档相等性的充分性。"
                 "内核可信上下文与本机 PrimInt63 和 PrimString 的基线相同。",""])
    (report/"REPORT.md").write_text("\n".join(text))


def derive(build, jobs, folder):
    before=inputs()
    config_file=build/"providers/config.json"
    contents=config_file.read_bytes() if config_file.exists() else None
    providers=json.loads(contents) if contents else None
    config=shutil.which("llvm-config")
    if not config:
        raise RuntimeError("llvm-config missing")
    tools=Path(output(config,"--bindir"))
    clang=tools/"clang++"
    compile_flags=shlex.split(output(config,"--cxxflags"))
    passlibs=shlex.split(output(config,"--ldflags","--libs","core","bitwriter","passes","--system-libs"))
    draft=folder/"capture.so"
    run([clang,*compile_flags,"-O2","-fPIC","-shared",HERE/"capture-pass.cpp","-o",draft,*passlibs],
        build,folder/"capture-build.log")
    plugin=build/f"GuidanceIR-{digest(draft)[:16]}.so"
    draft.replace(plugin)
    print("1/5  Compiling production objects with read-only IR capture",flush=True)
    run(["cmake","-S",ROOT,"-B",build,"-G","Ninja","-DCMAKE_BUILD_TYPE=Release",
         "-DGUIDANCE_BUILD_TESTS=OFF",f"-DCMAKE_CXX_COMPILER={clang}",
         "-DCMAKE_CXX_COMPILER_LAUNCHER="+";".join(ir.launcher(plugin))],ROOT,build/"configure.log")
    run(["cmake","--build",build,"--target","Guidance","--parallel",str(jobs)],ROOT,build/"production.log")
    report=folder/"report"
    report.mkdir()
    targets=ir.commands(build)
    sources={str(path):digest(path) for path,_ in targets}
    print("2/5  Binding captured frontend and backend IR to linked object files",flush=True)
    units=ir.objects(build,folder/"units",plugin)
    root=ir.driver(build,tools,folder)
    for u in units:
        sources.update({u["path"]:u["object"],u["path"]+".front.bc":u["front"],
                        u["path"]+".back.bc":u["back"]})
    sources[str(plugin)]=digest(plugin)
    sources[str(build/"Guidance")]=digest(build/"Guidance")
    shutil.copyfile(folder/"units/units.json",report/"units.json")
    shutil.copyfile(folder/"units/prerequisites.json",report/"prerequisites.json")
    if len(units)+len(json.loads((report/"prerequisites.json").read_text()))!=len(targets):
        raise RuntimeError("Translation unit inventory changed")
    print("3/5  Linking compiler bodies and lifting the composed entry",flush=True)
    kit=qt.inventory(build,tools,folder)
    sources.update(kit["libraries"])
    runtime=providers["runtime"] if providers else {}
    if any(digest(Path(f))!=h for f,h in runtime.items()):
        raise RuntimeError("Runtime IR differs from prepared input")
    sources.update(runtime)
    dump(report/"providers.json",dict(qt=kit,runtime=runtime))
    run([tools/"llvm-link",*[folder/"units"/(u["unit"]+".bc") for u in units],folder/"root.bc",*runtime,
         "-o",folder/"module.bc"],build,folder/"link.log")
    run([tools/"opt","-passes=function(mem2reg)",folder/"module.bc","-o",folder/"ssa.bc"],
        build,folder/"promote.log")
    libraries=shlex.split(output(config,"--ldflags","--libs","core","bitreader","analysis","--system-libs"))
    run([clang,*compile_flags,"-O2",HERE/"lower.cpp","-o",folder/"lower",*libraries],
        build,folder/"lower-build.log")
    lower=[folder/"lower",folder/"ssa.bc","Editor::codecRoundTrip",folder/"qt-symbols.tsv",kit["headers"]]
    with (folder/"root.jsonl").open("w") as sink:
        subprocess.run(lower,stdout=sink,cwd=build,check=True)
    seed=frontier.make(folder/"root.jsonl",folder)
    target=production.common(folder/"root.jsonl",seed)
    with (folder/"graph.jsonl").open("w") as sink:
        subprocess.run([*lower,target],stdout=sink,cwd=build,check=True)
    print("4/5  Specializing instruction reductions from the linked image",flush=True)
    statistics=translate(folder/"graph.jsonl",report)
    if statistics["entry"]!=root:
        raise RuntimeError("Driver is not the root of the extracted code")
    run([clang,*compile_flags,"-O2",HERE/"interface.cpp","-o",folder/"interface",*libraries],
        build,folder/"interface-build.log")
    statistics["checked_qt_abi"]=qt.validate(folder/"interface",folder/"ssa.bc",folder/"graph.jsonl",report)
    metadata=frontier.make(folder/"graph.jsonl",report)
    run([clang,*compile_flags,"-O2",HERE/"instrument.cpp","-o",folder/"instrument",*libraries],
        build,folder/"instrument-build.log")
    app=folder/"ssa.bc"
    if runtime:
        run([tools/"llvm-link",*[folder/"units"/(u["unit"]+".bc") for u in units],folder/"root.bc",
             "-o",folder/"app.bc"],build,folder/"app-link.log")
        app=folder/"application.bc"
        run([tools/"opt","-passes=function(mem2reg)",folder/"app.bc","-o",app],
            build,folder/"app-promote.log")
    print("Deriving the source ABI and writer dispatch without verification macros",flush=True)
    projection=production.bind(build,targets,folder/"graph.jsonl",metadata,tools,folder,report)
    if projection["loop"]!=target:
        raise RuntimeError("Shared result producer changed across closure expansion")
    metadata["source"]=projection
    statistics["writer_entries"]=len(projection["wrappers"])
    print("Building the independent native observation channel",flush=True)
    layout=native.instrument(folder/"graph.jsonl",metadata,app,runtime,tools,folder,report)
    for port in projection["ports"]:
        hooked,=[s for s in layout["ports"] if s["function"]==port["symbol"]]
        i,j,k,l=hooked["arguments"]
        if hooked["start"]!=port["body"] or (i+j,k+l)!=(port["doc"]+1,port["wire"]+1):
            raise RuntimeError("Native observation differs from the production call ABI")
    run([clang,*compile_flags,"-O2",HERE/"erasure.cpp","-o",folder/"erasure",*libraries],
        build,folder/"erasure-build.log")
    with (folder/"observe.map").open() as spec:
        cert=json.loads(subprocess.check_output([folder/"erasure",app,folder/"observed.bc"],
                                                stdin=spec,text=True,cwd=build))
    if cert["instructions"]!=layout["observed_instructions"]:
        raise RuntimeError("Incomplete observer erasure")
    dump(report/"erasure.json",cert)
    with (folder/"observe-link.log").open("w") as log:
        native.link(build,folder,tools,log,statistics["entry"],digest(folder/"ssa.bc"))
    statistics.update(observed_instructions=layout["observed_instructions"],
                      native_observer=digest(folder/"GuidanceObserved"),application_ir=digest(app))
    print("5/5  Checking the generated proof with the independent Rocq kernel",flush=True)
    order=check_rocq(report)
    statistics["residuals"]=frontier.export(report,metadata)
    if before!=inputs() or ir.commands(build)!=targets or any(digest(Path(k))!=v for k,v in sources.items()):
        raise RuntimeError("Inputs changed during verification. The new proof cannot be published.")
    if contents!=(config_file.read_bytes() if config_file.exists() else None):
        raise RuntimeError("Dependency configuration changed during capture")
    summary=dict(units=len(units),qt_units=0,runtime_units=len(runtime),**statistics,
                 coverage="kernel-checked reduction for the extracted interpreter",
                 application_correctness="open")
    report_text(report,summary)
    dump(report/"manifest.json",dict(inputs=before,translation_units=sources,summary=summary,proof_order=order,
        llvm=output(config,"--version"),rocq=output("rocq","--version"),
        linked_ir=digest(folder/"ssa.bc"),driver=digest(folder/"root.bc"),
        production_binary=sources[str(build/"Guidance")],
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
            (run_dir/"GuidanceObserved").replace(build/"GuidanceObserved")
            dump(state,dict(status="derived",**summary))
        except BaseException:
            dump(state,dict(status="incomplete",directory=str(run_dir)))
            raise
        shutil.rmtree(run_dir)
        print(f"Checked {summary['residuals']} residuals. {summary['suspended']} suspended IR locations. "
              f"Application correctness open. Report: {path/'REPORT.md'}")
        if args.require_closed and summary["application_correctness"]!="proved":
            return 2
    return 0


if __name__=="__main__":
    sys.exit(main())
