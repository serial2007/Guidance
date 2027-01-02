"""Translate LLVM operations, never a list of business obligations.

The bytecode is a compact, length-prefixed stream and an offset table.
Every direct call refers to its linked body. There is no replacement
handler for an unknown effect. Keep the original row for every stop.
"""
from collections import Counter
from pathlib import Path
import json
import gzip


INTRINSICS = {
    "llvm.lifetime.start.p0":"start_life", "llvm.lifetime.end.p0":"end_life",
    "llvm.memcpy.p0.p0.i64":"copy", "llvm.memmove.p0.p0.i64":"move",
    "llvm.memset.p0.i64":"fill", "llvm.assume":"assume",
    "llvm.expect.i64":"expect","llvm.expect.i1":"expect",
    "llvm.trap":"trap",
    **{f"llvm.{op}.{width}":tag for width in ("i32","i64") for op,tag in (
        ("uadd.with.overflow","uadd_overflow"), ("umul.with.overflow","umul_overflow"),
        ("ctlz","ctlz"),("cttz","cttz"))},
}
FLOAT_INTRINSICS={"llvm.fmuladd.f64":10,"llvm.ceil.f64":11,"llvm.floor.f64":12,"llvm.round.f64":13}
ARITHMETIC={"fadd":1,"fsub":2,"fmul":3,"fdiv":4,"sitofp":5,"uitofp":6,"fneg":7}
PURE = set("add sub mul sdiv udiv urem srem shl ashr lshr and xor or zext sext trunc "
           "ptrtoint inttoptr select unreachable resume ret phi br switch extractvalue "
           "insertvalue".split())
MASK=(1<<32)-1


def operand(v):
    width=v["bits"]
    if "reg" in v:
        return [0,width,v["reg"],0]
    if "global" in v:
        return [2,width,v["global"],v.get("delta",0)]
    if "int" in v:
        value=int(v["int"])
        if value < 0 or value.bit_length()>width or value.bit_length()>64:
            raise ValueError("Unrepresentable LLVM constant")
        return [1,width,value & MASK,value >> 32]
    if v.get("constant","").endswith(" poison"):
        return [3,width,0,0]
    return None


def constant(value,bits=64):
    return {"int":value % (1<<bits),"bits":bits}


def lower(r, functions):
    op=r["op"]
    args=list(r["args"])
    succ=r["next"]
    x=y=z=0
    why=None
    if r.get("vector"):
        why="unsupported vector semantics"
    elif op in ("call","invoke"):
        normal=succ[0] if op=="invoke" else r["pc"]+1
        landing=succ[1]+1 if op=="invoke" else 0
        if r.get("bundles") or r.get("musttail"):
            why="nonstandard call ABI"
        elif op=="call" and r["mode"]=="intrinsic" and r.get("binary64") and r["callee"] in FLOAT_INTRINSICS:
            op,x="fmath",FLOAT_INTRINSICS[r["callee"]]
        elif op=="call" and r["mode"]=="intrinsic" and r.get("binary64") and r["callee"]=="llvm.is.fpclass.f64":
            op,x="fpint",9
        elif r["mode"] in ("qt","library","tex"):
            c=r["contract"]
            def descriptor(a):
                flags=sum(int(a.get(key,False))<<i for i,key in
                          enumerate(("nonnull","defined","sret","returned","readonly")))
                return [flags,a["bytes"],a["align"],0]
            flags=sum(int(c[key])<<i for i,key in enumerate(("nounwind","noreturn","readonly")))
            fields=descriptor(c["result"])
            fields[3]=flags | c["storage"]
            for value,desc in zip(args,c["params"],strict=True):
                data=operand(value)
                if data is None:
                    why="unsupported library operand "+value["constant"][:100]
                    break
                fields.extend(descriptor(desc)+data)
            if not why:
                return ("library" if r["mode"]=="tex" else r["mode"]),[r["block"],r["dst"],r["bits"],c["symbol"],normal,landing,*fields],None
        elif op=="call" and r["mode"]=="intrinsic" and r.get("invariantSize") and "global" in args[1]:
            op,x,y="protect",normal,r["invariantSize"]
        elif (op=="call" and r["mode"]=="intrinsic" and r.get("threadSymbol") and
              r["bits"]==64 and len(args)==1 and set(args[0])=={"global","bits"} and args[0]["bits"]==64):
            op="tls"
        elif r["mode"]=="indirect":
            op="indirect"
            x,y,z=r["signature"],normal,landing
            args.insert(0,r["address"])
        elif r["mode"]=="direct":
            fn=functions[r["target"]]
            # A variadic declaration can be called with just its fixed
            # parameters. No slots are invented for absent arguments.
            # An actual va_arg, unsupported operand or extra argument
            # still blocks the corresponding instruction.
            if (len(fn["inputs"])!=len(args) or
                (fn["variadic"] and (not r.get("fixedOnly") or
                 [a["bits"] for a in args]!=[a["bits"] for a in fn["inputs"]]))):
                why="variable or mismatched arguments"
            else:
                x,y,z=fn["entry"],normal,landing
                if [v["reg"] for v in fn["inputs"]]!=list(range(1,len(args)+1)):
                    raise ValueError("nonconsecutive formal registers")
        elif r["mode"]=="intrinsic" and r["callee"] in INTRINSICS:
            op=INTRINSICS[r["callee"]]
            x=normal
        else:
            why=r["mode"]+" "+r["callee"]
    elif op=="alloca":
        if "stride" not in r:
            why="scalable allocation"
        else:
            x,y=r["stride"],r["align"]
    elif op=="atomicrmw":
        if (r["action"] in ("add","sub","or","xchg") and not r["volatile"] and
                r["system"] and r["bits"] in (8,16,32,64) and r["ordering"] in (2,4,5,6,7)):
            op="rmw_"+r["action"]
            x,y=r["align"],r["ordering"]
        else:
            why="unsupported atomic read-modify-write"
    elif op=="store" and "record" in r and not r["ordered"]:
        op="record"
        x,y=r["align"],args[0]["bits"]
        args=[args[1]]
        for field in r["record"]:
            args.extend((constant(field["offset"]),field["value"]))
    elif op in ("load","store"):
        if r["ordered"]:
            w=r["bits"] if op=="load" else args[0]["bits"]
            orders=(2,4,7) if op=="load" else (2,5,7)
            if r["ordering"] in orders and not r["volatile"] and r["system"] and w in (8,16,32,64):
                op="atomic_"+op
                y=r["ordering"]
            else:
                why="unsupported atomic or volatile access"
        x=r["align"]
    elif op=="getelementptr":
        if "displacement" not in r:
            why="nonlinear layout"
        else:
            args=[args[0],constant(r["displacement"])]
            for item in r["terms"]:
                args.extend((item["arg"],constant(item["stride"])))
            x=int(r["bounds"])
    elif op=="fptrunc" and r.get("binary64") and r["bits"]==32:
        op="narrow"
    elif op=="fptosi" and r.get("binary64") and 0<r["bits"]<=64:
        op,x="fpint",8
    elif op in ARITHMETIC:
        widths=[a["bits"] for a in args]
        if not r.get("binary64") or r["bits"]!=64:
            why="non-binary64 or non-IEEE arithmetic"
        elif op in ("sitofp","uitofp") and not (len(widths)==1 and 0<widths[0]<=64):
            why="unsupported integer conversion width"
        elif op in ("fadd","fsub","fmul","fdiv") and widths!=[64,64]:
            why="unsupported floating operands"
        elif op=="fneg" and widths!=[64]:
            why="unsupported floating operand"
        else:
            x=ARITHMETIC[op]
            op="fmath"
    elif op=="fcmp":
        if (r.get("binary64") and r["bits"]==1 and len(args)==2 and
                all(a["bits"]==64 for a in args) and 0<=r["fpMask"]<16):
            x=r["fpMask"]
        else:
            why="non-binary64 or non-IEEE floating comparison"
    elif op=="icmp":
        if "predicate" not in r:
            # Only equality/inequality of ordinary lowered pointers is
            # modeled. The exporter supplies their actual predicate.
            why="pointer comparison without predicate"
        else:
            op="cmp_"+r["predicate"]
    elif op in ("insertvalue","extractvalue"):
        x,y=r["shift"],r["fieldBits"]
    elif op=="landingpad":
        if r.get("pointerOnly") and r["bits"]==128:
            op="catch"
        elif r["clauses"] or not r["cleanup"]:
            why="exception matching personality"
    elif op=="switch":
        x=succ[0]
        args=[args[0]]
        for v,target in zip(r["cases"],succ[1:],strict=True):
            args.extend((v,constant(target)))
    elif op=="phi":
        args=[v for pair in zip(map(constant,r["incoming"]),args,strict=True) for v in pair]
    elif op=="br":
        x=succ[0]
        y=succ[-1]
    elif op in PURE:
        x=int(r.get("nsw",False))+2*int(r.get("nuw",False))+4*int(r.get("exact",False))
    else:
        why="unsupported LLVM instruction "+op
    fields=[]
    for v in args:
        data=operand(v)
        if data is None and op=="phi" and v.get("constant","").endswith(" undef"):
            data=[4,v["bits"],0,0]
        if data is None:
            why=why or ("constant "+v["constant"][:120])
            break
        fields+=data
    if why:
        # No value, branch choice or continuation is invented here.
        # The address identifies the entire unmodified instruction in IR.
        op="suspend"
    return op,[r["block"],r["dst"],r["bits"],x,y,z,*fields],why


def varint(n):
    if not 0<=n<=MASK:
        raise ValueError(n)
    a=bytearray()
    while n>=32:
        a.append(72+(n&31))
        n>>=5
    a.append(40+n)
    return a


def address(n):
    if not 0<=n<1<<30:
        raise ValueError(n)
    return bytes(40+((n>>(5*i))&31) for i in range(6))


def literal(data):
    # Codes 40..103 avoid quote, line breaks and non-ASCII input.
    return '"'+data.decode('ascii')+'"%pstring'


def translate(graph, out, channels):
    functions={}
    slots=[]
    with graph.open() as lines:
        for line in lines:
            obj=json.loads(line)
            if "table" in obj:
                slots.append(obj)
            if "function" in obj:
                functions[obj["function"]]=obj
    kinds={}
    text=bytearray()
    pointers=bytearray()
    tally=Counter()
    boundaries=[]
    deferred=[]
    exact_only=[]
    endpoints=[]
    contracts={}
    libraries={}
    origins=Counter()
    count=0
    # These names select the comparison against the preceding artifact
    # only. Neither reachability nor lowering depends on their presence.
    before=("_ZN8Markdown5writeEP13QTextDocumentbb",
            "_ZN8Markdown4readEP13QTextDocument7QStringRKSt8functionIFviEEPKNS_11SourceLinesE")
    with graph.open() as lines, gzip.open(out/"ir.jsonl.gz","wt",compresslevel=4) as sink:
        for line in lines:
            r=json.loads(line)
            if "function" in r:
                sink.write(line)
                fn=r
                block=-1
                rank=-1
                continue
            if "op" not in r:
                sink.write(line)
                continue
            if r["pc"]!=count:
                raise ValueError("missing or repeated instruction")
            if block!=r["block"]:
                block=r["block"]
                rank+=1
            op,data,reason=lower(r,functions)
            if op=="fmath" and r["op"] in ("sitofp","uitofp") and r["args"][0]["bits"]>53:
                exact_only.append(dict(pc=count,owner=fn["symbol"],block=rank,offset=count-block,
                    source=r["location"],op=r["op"],operand=r["args"][0]))
            if op=="phi":
                for incoming,arg in zip(r["incoming"],r["args"],strict=True):
                    if arg.get("constant","").endswith(" undef"):
                        deferred.append(dict(pc=count,owner=fn["symbol"],block=rank,offset=count-block,
                            incoming=incoming,source=r["location"],operand=arg))
            if op=="library":
                c=r["contract"]
                libraries.setdefault(c["symbol"],dict(name=r["callee"],scope=r["mode"],origin=c["origin"],storage=c["storage"],calls=[]))["calls"].append(count)
            if op=="qt":
                c=r["contract"]
                origin=c["origin"]
                origins["header" if origin.startswith("/") else "export"]+=1
                contracts.setdefault(c["symbol"],dict(name=r["callee"],origin=origin,calls=[]))["calls"].append(count)
            tag=kinds.setdefault(op,len(kinds)+1)
            r["reduction"]={"offset":len(text),"op":op,"fields":data,"reason":reason}
            sink.write(json.dumps(r,separators=(",",":"))+"\n")
            pointers.extend(address(len(text)))
            text.extend(varint(len(data)+1))
            text.extend(varint(tag))
            for v in data:
                text.extend(varint(v))
            tally[op]+=1
            if reason or fn["symbol"] in before:
                entry=dict(pc=count,owner=fn["symbol"],block=rank,offset=count-block,
                           source=r["location"],op=r["op"],callee=r.get("callee",""),transfer=op,reason=reason)
                if reason:
                    boundaries.append(entry)
                if fn["symbol"] in before:
                    entry["side"]="encode" if fn["symbol"]==before[0] else "decode"
                    endpoints.append(entry)
            count+=1
    if not functions or functions[1]["entry"]!=0 or not count:
        raise ValueError("empty program")
    if len(pointers)!=count*6:
        raise ValueError("lost PC")
    (out/"exact-only.json").write_text(json.dumps(exact_only,indent=1)+"\n")
    (out/"deferred.json").write_text(json.dumps(deferred,indent=1)+"\n")
    (out/"boundaries.json").write_text(json.dumps(boundaries,indent=1)+"\n")
    (out/"endpoints.json").write_text(json.dumps(endpoints,indent=1)+"\n")
    (out/"library-contracts.json").write_text(json.dumps(libraries,indent=1)+"\n")
    (out/"qt-contracts.json").write_text(json.dumps(contracts,indent=1)+"\n")
    (out/"opcodes.json").write_text(json.dumps(kinds,indent=1)+"\n")
    src=["From Corelib Require Import Numbers.Cyclic.Int63.PrimInt63 Strings.PrimString.",
         "Require Import Code Memory Semantics Contracts.",
         "Local Open Scope uint63_scope.",
         f"Definition dictionary (n:int):Tag :="]
    for op,tag in kinds.items():
        if not op.replace("_","").isalnum():
            raise ValueError(op)
        src.append(f" if PrimInt63.eqb n {tag} then Op_{op} else")
    src.extend([" Op_invalid.","Definition linked_slots:list Relocation:="])
    for slot in slots:
        target=functions[slot["target"]]["entry"]
        src.append(" relocation {table} {offset} {address} {signature} ".format(**slot)+f"{target} ::")
    src.extend([" nil.","Definition abiChannels:list (Id*list Id):="])
    for pc,words in sorted(channels.items()):
        seq="::".join(str(w) for w in words)+"::nil"
        src.append(f" ({pc},{seq})::")
    src.extend([" nil.",f"Definition offsets:PrimString.string:={literal(pointers)}.",
                f"Definition stream:PrimString.string:={literal(text)}.",
                f"Definition image:=program {count} offsets stream dictionary linked_slots abiChannels."])
    (out/"NativeCodec.v").write_text("\n".join(src)+"\n")
    return dict(qt_functions=len(contracts),qt_origins=dict(origins),functions=len(functions),slots=len(slots),instructions=count,operations=dict(tally),
                suspended=len(boundaries),deferred_edges=len(deferred),wide_integer_sites=len(exact_only),entry=functions[1]["symbol"],bytes=len(text))
