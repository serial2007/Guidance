"""Consume the IR sealed by the same Clang invocations that built Guidance."""
import json
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
from capture_compile import digest

HERE=Path(__file__).resolve().parent


def launcher(plugin):
    return [sys.executable,"-B",str(HERE/"capture_compile.py"),str(plugin)]


def inventory(build):
    commands=subprocess.check_output(["ninja","-t","commands","Guidance"],
                                     text=True,cwd=build).splitlines()
    result=[]
    for line in commands:
        args=shlex.split(line)
        if "-c" not in args:
            continue
        if len(args)<6 or args[:4]!=launcher(args[3]):
            raise RuntimeError(f"Not a captured production command: {line}")
        plugin=Path(args[3])
        cmd=args[4:]
        if not Path(cmd[0]).name.startswith("clang++") or "-o" not in cmd:
            raise RuntimeError(f"Unknown compiler: {line}")
        source=(build/cmd[cmd.index("-c")+1]).resolve()
        obj=(build/cmd[cmd.index("-o")+1]).resolve()
        result.append((source,cmd,obj,plugin))
    if not result:
        raise RuntimeError("No application units")
    return result


def commands(build):
    result=[]
    for source,args,_,_ in inventory(build):
        flags=[]
        tokens=iter(args)
        for t in tokens:
            if t in ("-MT","-MF","-MQ","-o"):
                next(tokens)
            elif t not in ("-MD","-MMD"):
                flags.append(t)
        result.append((source,flags))
    return result


def objects(build,out,plugin):
    out.mkdir(parents=True,exist_ok=True)
    units=[]
    plugin_hash=digest(plugin)
    link=shlex.split(subprocess.check_output(["ninja","-t","commands","Guidance"],
                                             text=True,cwd=build).splitlines()[-1])
    linked=[(build/t).resolve() for t in link if t.endswith(".o")]
    available=inventory(build)
    by_object={r[2]:r for r in available}
    if len(by_object)!=len(available) or len(set(linked))!=len(linked) or not linked:
        raise RuntimeError("Ambiguous production object inventory")
    for i,obj in enumerate(linked):
        source,cmd,obj,loaded=by_object.pop(obj)
        if plugin!=loaded:
            raise RuntimeError(f"Unit not bound to the final link: {obj}")
        record=json.loads(Path(str(obj)+".guidance.json").read_text())
        if (record["command"]!=cmd or record["plugin"]!=plugin_hash or
                record["object"]!=digest(obj)):
            raise RuntimeError(f"Stale object receipt: {obj}")
        name=f"{i:03d}-{source.name}"
        for phase in ("front","back"):
            origin=Path(str(obj)+f".{phase}.bc")
            if digest(origin)!=record[phase]:
                raise RuntimeError(f"Changed {phase} IR: {obj}")
            if phase=="front":
                shutil.copyfile(origin,out/(name+".bc"))
        units.append(dict(**record,unit=name,source=str(source),path=str(obj),digest=record["front"]))
    (out/"prerequisites.json").write_text(json.dumps(
        [dict(source=str(src),object=str(obj),reason="dependency absent from linker arguments")
         for src,_,obj,_ in by_object.values()],indent=1)+"\n")
    (out/"units.json").write_text(json.dumps(units,indent=1)+"\n")
    return units


def driver(build,tools,folder):
    source,args=next(x for x in commands(build) if x[0].name=="main.cpp")
    cmd=[t if t!=str(source) else str(HERE/"entry.cpp") for t in args]
    if str(HERE/"entry.cpp") not in cmd:
        raise RuntimeError("Cannot locate the compiler input")
    with (folder/"entry.log").open("w") as log:
        subprocess.run([*cmd,"-emit-llvm","-Xclang","-disable-llvm-passes","-gline-tables-only",
                        "-o",folder/"entry.bc"],cwd=build,stdout=log,stderr=subprocess.STDOUT,check=True)
    names=subprocess.check_output([tools/"llvm-nm","--defined-only","--format=posix",folder/"entry.bc"],
                                  text=True).splitlines()
    root,=[s.split()[0] for s in names if "codecRoundTrip" in s]
    adapters=[s.split()[0] for s in names if "codecPublish" in s or "codecDisplay" in s]
    if len(adapters)!=2:
        raise RuntimeError("Ambiguous verifier adapter definitions")
    wire=[s.split()[0] for s in names if s.split()[0].startswith("_ZN19GuidanceObservation4Wire")]
    kept=[root,*adapters,*wire]
    subprocess.run([tools/"llvm-extract",*["--func="+k for k in kept],folder/"entry.bc",
                    "-o",folder/"root.bc"],cwd=build,check=True)
    selected=subprocess.check_output([tools/"llvm-nm","--defined-only","--format=posix",
                                      folder/"root.bc"],text=True).splitlines()
    if sorted(s.split()[0] for s in selected)!=sorted(kept):
        raise RuntimeError(f"Unexpected definition imported from driver: {selected[:4]}")
    return root
