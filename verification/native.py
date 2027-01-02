"""Derive and build the native observation channel from SSA def-use facts."""
import json
from pathlib import Path
import shlex
import subprocess

HERE=Path(__file__).resolve().parent


def symbols(bc,tools):
    lines=subprocess.check_output([tools/"llvm-nm","--defined-only","--format=posix",bc],text=True)
    return {s.split()[0] for s in lines.splitlines() if s.strip()}


def measured(projection):
    return [*projection["wrappers"],projection["sequence"],projection["publisher"]]


def channels(projection):
    result={}
    for fn in [*measured(projection),projection["display"],projection["operandFrame"]]:
        def add(pc,widths):
            if pc in result or any(w<1 or w>64 for w in widths):
                raise ValueError("Unsupported or ambiguous ABI site")
            result[pc]=widths
        widths=[a["bits"] for a in fn["inputs"]]
        if widths[0]!=64:
            raise ValueError("Expected a 64-bit receiver or structure result")
        add(fn["entry"],widths)
        if fn is projection["operandFrame"]:
            # Measure the callee independently of the comparison probe.
            continue
        for ret in (fn["exits"] if "exits" in fn else [fn["exit"]]):
            # An indirect result reuses slot 0. A direct return carries
            # the actual ret operand, independently of every entry slot.
            add(ret,[64] if fn is projection["display"] else widths[:1])
    return result


def owner_views(projection,folder):
    """Generate the argument projection from the actual transfer operands.
    The outer record reads caller values, the inner one reads the values
    received after Qt copy construction. They never share a result buffer.
    """
    common=projection["sequence"]
    kinds=[p["type"] for p in common["params"]]
    if (kinds[:2]!=["QTextBlock","QTextBlock"] or kinds[-1]!="const CutSequence *" or
            any(k!="bool" for k in kinds[2:-1]) or
            [w["bits"] for w in common["inputs"]]!=[64,64,64]+[1]*(len(kinds)-3)+[64]):
        raise ValueError("Unrecognized structural writer ABI")
    def key(arg):
        if set(arg)!={"bits","reg"}:
            raise ValueError(f"Unknown argument register {arg}")
        return arg["reg"]
    def generate(outer):
        inputs=outer["inputs"]
        params=outer["params"]
        if len(inputs)!=len(params)+1:
            raise ValueError("Mismatched writer input arity")
        values={}
        for i,(arg,decl) in enumerate(zip(inputs[1:],params,strict=True),1):
            typ=decl["type"]
            width=arg["bits"]
            if width!=(1 if typ=="bool" else 64):
                raise ValueError("Unexpected ABI width for "+typ)
            if typ=="QTextDocument *":
                item=f"documentAt(words[{i}])"
            elif typ=="QTextBlock":
                item=f"blockAt(words[{i}])"
            elif typ=="bool":
                item=f"bool(words[{i}])"
            elif typ in ("const CutSequence &","const CutSequence *"):
                item=f"edgesAt(words[{i}])"
                typ="const CutSequence *"
            else:
                raise ValueError("Unrepresented C++ writer operand: "+typ)
            values[key(arg)]=(typ,item)
        if "transfer" in outer:
            locals_=set()
            for row in outer["prefix"]:
                if row["op"]=="alloca":
                    locals_.add(row["dst"])
                elif row["op"] in ("zext","trunc"):
                    arg,=row["args"]
                    pair=values[key(arg)]
                    if pair[0]!="bool" or not row["bits"]:
                        raise ValueError("Non-boolean promotion")
                    values[row["dst"]]=pair
                elif row["op"]=="call" and row.get("mode")=="qt":
                    target,src=row["args"]
                    reg=key(target)
                    if reg not in locals_ or reg in values:
                        raise ValueError("Ambiguous Qt object construction")
                    typ,expression=values[key(src)]
                    callee=row["callee"]
                    if typ=="QTextDocument *" and callee in ("_ZNK13QTextDocument5beginEv",
                                                            "_ZNK13QTextDocument9lastBlockEv"):
                        expression+=".begin()" if callee.endswith("5beginEv") else ".lastBlock()"
                    elif typ!="QTextBlock" or callee not in ("_ZN10QTextBlockC2ERKS_","_ZN10QTextBlockC1ERKS_"):
                        raise ValueError("Unsupported Qt access or copy: "+callee)
                    values[reg]=("QTextBlock",expression)
                else:
                    raise ValueError("Unprojected argument preparation")
            args=outer["transfer"]["args"][1:]
        else:
            args=inputs[1:]
        expressions=[]
        for typ,arg in zip(kinds,args,strict=True):
            if "int" in arg:
                if typ=="bool" and arg["int"] in ("0","1"):
                    expression=("false","true")[int(arg["int"])]
                elif typ=="const CutSequence *" and arg["int"]=="0":
                    expression="nullptr"
                else:
                    raise ValueError("Unexpected literal writer operand")
            else:
                received,expression=values[key(arg)]
                if received!=typ:
                    raise ValueError("Ill-typed lowered argument")
            expressions.append(expression)
        return dict(entry=outer["entry"],words=len(inputs),expressions=expressions)
    layouts=[generate(fn) for fn in [*projection["wrappers"],common]]
    lines=[f"constexpr auto publisherSite={projection['publisher']['entry']}u;",
           "void observeOwner(Invocation &c, const std::vector<std::uint64_t> &words) {",
           "  switch (c.function) {"]
    for spec in layouts:
        lines.append(f"  case {spec['entry']}u:")
        lines.append(f"    if (words.size()=={spec['words']})")
        lines.append("      readOwner(c,words[1],"+",".join(spec["expressions"])+");")
        lines.append("    break;")
    lines.extend(["  }","}",""])
    (folder/"owner-views.inc").write_text("\n".join(lines))
    return layouts


def configure(graph,metadata,application,tools,folder):
    functions={}
    root={}
    tls=[]
    labels={}
    for line in graph.open():
        r=json.loads(line)
        if "global" in r:
            labels[r["global"]]=r["symbol"]
        if "threadSymbol" in r:
            tls.append((r["pc"],r["args"][0]["global"],r["threadSymbol"],fn["symbol"]))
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
    compare=root[flow["comparison"]]
    if (compare.get("mode")!="direct" or len(compare["args"])!=3 or
            compare["args"][-1]!=flow["decoded"] or compare["bits"]!=1):
        raise ValueError("Unbound comparison call")
    # In/out objects and wire are real ABI arguments, including sret.
    bindings={
        write["target"]:(index(write,"input"),0,0,index(write,"wire")),
        read["target"]:(0,len(read["args"])+1,index(read,"wire"),0)
    }
    selected={f["symbol"] for f in measured(metadata["source"])}
    for i,fn in functions.items():
        if fn["symbol"] in selected:
            bindings.setdefault(i,(0,0,0,1))
    available=symbols(application,tools)
    sites=0
    info=[]
    with (folder/"observe.map").open("w") as spec:
        frozen=root[flow["freeze"]]
        slot=index(frozen,"input")-1
        resumed=read["next"][0] if read["op"]=="invoke" else read["pc"]+1
        if root[resumed]["op"]=="phi" or read["dst"]!=flow["decoded"]["reg"]:
            raise ValueError("Unrepresented document observation point")
        views=dict(freeze=frozen["pc"],input_slot=slot,decode=read["pc"],resumed=resumed)
        print(compare["pc"],len(compare["args"])-2,len(compare["args"])-1,
              frozen["pc"],slot,read["pc"],resumed,metadata["source"]["operandFrame"]["entry"],file=spec)
        for i,fn in functions.items():
            name=fn["symbol"]
            if name not in available:
                raise ValueError(f"Unmatched native function {name}")
            ports=bindings.get(i,(0,0,0,0))
            print(fn["entry"],fn["count"],*ports,name,file=spec)
            sites+=fn["count"]
            if i in bindings:
                if not fn["returns"]:
                    raise ValueError("No return instruction in endpoint")
                info.append(dict(function=name,start=fn["entry"],returns=fn["returns"],
                                 arguments=ports))
    if {row["function"] for row in info}!=selected|{read["callee"]}:
        raise ValueError("Missing native port")
    if any(labels[g]!=name for pc,g,name,fn in tls):
        raise ValueError("Invalid TLS relocation")
    locals_=[dict(pc=pc,symbol=name) for pc,g,name,fn in tls if fn in available]
    return dict(documents=views,tls=locals_,comparison=compare["pc"],owner_views=owner_views(metadata["source"],folder),channels=channels(metadata["source"]),observed_instructions=sites,ports=info)


def instrument(graph,metadata,app,tools,folder,report):
    layout=configure(graph,metadata,app,tools,folder)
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
    flags=shlex.split(subprocess.check_output(["pkg-config","--cflags","Qt6Widgets","Qt6Svg","Qt6Network","Qt6PrintSupport"],text=True))
    subprocess.run([clang,"-std=c++17","-O1","-fPIC",f'-DGUIDANCE_ABI_ROOT="{root}"',f'-DGUIDANCE_IMAGE_ID="{image_id}"',*flags,"-I",folder,"-I",HERE.parent/"src","-I",HERE.parent/"third_party/qmarkdowntextedit","-c",HERE/"observe.cpp","-o",folder/"observe.o"],
                   check=True,stdout=log,stderr=subprocess.STDOUT)
    subprocess.run([clang,"-O0","-fPIC","-Wl,--export-dynamic-symbol=guidance_capture_disposable_editor",
                    "-Wl,--export-dynamic-symbol=guidance_capture_region",
                    "-Wl,--export-dynamic-symbol=guidance_capture_packet",folder/"observed.bc",folder/"observe.o",*libs,
                    "-o",folder/"GuidanceObserved"],cwd=build,check=True,stdout=log,stderr=subprocess.STDOUT)
