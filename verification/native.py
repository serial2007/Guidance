"""Derive and build the native observation channel from SSA def-use facts."""
import json
from pathlib import Path
import shlex
import subprocess

HERE=Path(__file__).resolve().parent


def symbols(bc,tools):
    lines=subprocess.check_output([tools/"llvm-nm","--defined-only","--format=posix",bc],text=True)
    return {s.split()[0] for s in lines.splitlines() if s.strip()}


def configure(graph,metadata,application,providers,tools,folder):
    functions={}
    root={}
    for line in graph.open():
        r=json.loads(line)
        if "function" in r:
            fn=r
            functions[r["function"]]=r
            r["count"]=0
            r["returns"]=[]
        if "op" in r:
            fn["count"]+=1
            if r["op"]=="ret":
                fn["returns"].append(r["pc"])
            if fn["function"]==1:
                root[r["pc"]]=r
    flow=metadata["handoff"]
    write,read=(root[flow[k]] for k in ("encode","decode"))
    def index(call,key):
        positions=[i for i,arg in enumerate(call["args"],1) if arg==flow[key]]
        arg,=positions
        return arg
    # In/out objects and wire are real ABI arguments, including sret.
    bindings={
        write["target"]:(index(write,"input"),0,0,index(write,"wire")),
        read["target"]:(0,index(read,"decoded"),index(read,"wire"),0)
    }
    available=symbols(application,tools)
    runtime=set().union(*(symbols(bc,tools) for bc in providers))
    stops={}
    sites=0
    info=[]
    with (folder/"observe.map").open("w") as spec:
        for i,fn in functions.items():
            name=fn["symbol"]
            if name not in available:
                if name not in runtime or i in bindings:
                    raise ValueError(f"Unmatched native function {name}")
                stops[name]=fn["entry"]
                continue
            ports=bindings.get(i,(0,0,0,0))
            print(fn["entry"],fn["count"],*ports,name,file=spec)
            sites+=fn["count"]
            if i in bindings:
                if not fn["returns"]:
                    raise ValueError("No return instruction in endpoint")
                info.append(dict(function=name,start=fn["entry"],returns=fn["returns"],
                                 arguments=ports))
    if len(info)!=2:
        raise ValueError("Missing native port")
    return dict(observed_instructions=sites,runtime_only=stops,ports=info)


def instrument(graph,metadata,app,providers,tools,folder,report):
    layout=configure(graph,metadata,app,providers,tools,folder)
    out=folder/"observed.bc"
    with (folder/"observe.map").open() as spec, (folder/"returns.txt").open("w") as log:
        subprocess.run([folder/"instrument",app,out],stdin=spec,stdout=log,check=True)
    hooks=[tuple(map(int,line.split())) for line in (folder/"returns.txt").read_text().splitlines()]
    expected=[(f["start"],r,f["arguments"][1],f["arguments"][3])
              for f in layout["ports"] for r in f["returns"]]
    if sorted(hooks)!=sorted(expected):
        raise ValueError("Inconsistent return coverage")
    (report/"observation.json").write_text(json.dumps(layout,indent=1)+"\n")
    return layout


def link(build,folder,tools,log,root,image_id):
    # Reuse the production link libraries, not a separate editor or parser.
    lines=subprocess.check_output(["ninja","-t","commands","Guidance"],cwd=build,text=True).splitlines()
    command=shlex.split(lines[-1])
    libs=command[command.index("-o")+2:]
    if "&&" in libs:
        libs=libs[:libs.index("&&")]
    clang=tools/"clang++"
    flags=shlex.split(subprocess.check_output(["pkg-config","--cflags","Qt6Widgets"],text=True))
    subprocess.run([clang,"-std=c++17","-O1","-fPIC",f'-DGUIDANCE_ABI_ROOT="{root}"',f'-DGUIDANCE_IMAGE_ID="{image_id}"',*flags,"-c",HERE/"observe.cpp","-o",folder/"observe.o"],
                   check=True,stdout=log,stderr=subprocess.STDOUT)
    subprocess.run([clang,"-O0","-fPIC","-Wl,--export-dynamic-symbol=guidance_capture_codec",
                    "-Wl,--export-dynamic-symbol=guidance_capture_packet",folder/"observed.bc",folder/"observe.o",*libs,
                    "-o",folder/"GuidanceObserved"],cwd=build,check=True,stdout=log,stderr=subprocess.STDOUT)
