"""Recover the shared Boolean source and every forwarded use from SSA.

Walk values, not callee names or expected PCs. A cast is an instruction,
a formal gets its own register number, and branch uses are sinks. Any
additional load, unsupported use or cycle stops certificate generation.
"""
from collections import defaultdict
import json


def routes(functions, code, compare):
    by_pc = {r["pc"]:r for r in code[1]}
    origin = by_pc[compare]["target"]
    producers = {}
    uses = defaultdict(list)
    # Do not index unrelated application bodies.
    def index(fn):
        if fn not in producers:
            producers[fn] = {r["dst"]:r for r in code[fn]}
            for row in code[fn]:
                for slot,arg in enumerate(row["args"]):
                    if "reg" in arg:
                        uses[fn,arg["reg"]].append((row,slot))
        return producers[fn]
    def backward(fn, arg):
        defs = index(fn)
        seen = set()
        while arg.get("reg") in defs:
            reg = arg["reg"]
            if reg in seen:
                raise ValueError("Cyclic comparator argument")
            seen.add(reg)
            op = defs[reg]
            if op["op"] == "load":
                return op["pc"]
            if op["op"] not in ("trunc","zext"):
                break
            arg, = op["args"]
        raise ValueError("No unique captured argument source")
    consumers = [(row,slot,arg) for row in code[origin] if row.get("mode")=="direct"
                 for slot,arg in enumerate(row["args"]) if arg["bits"]==1]
    loads = {backward(origin,arg) for _,_,arg in consumers}
    if len(consumers)<2 or len(loads)!=1:
        raise ValueError("Document decisions do not share a captured value")
    load, = loads
    instruction, = [op for op in code[origin] if op["pc"]==load]
    if instruction["bits"]!=8:
        raise ValueError("Unsupported Boolean representation")
    walked = []
    def visit(fn, reg, trail, seen):
        if (fn,reg) in seen:
            raise ValueError("Source requires a loop invariant")
        index(fn)
        edges = uses[fn,reg]
        if not edges:
            raise ValueError("Lost a comparator parameter")
        for op,k in edges:
            slot = op["args"][k]
            step = dict(pc=op["pc"],slot=k,width=slot["bits"],source=reg,
                        function=fn,location=op.get("location"),op=op["op"])
            path = trail + [step]
            if op["op"]=="br" and slot["bits"]==1 and len(op["next"])==2:
                walked.append(path)
            elif op["op"] in ("trunc","zext") and k==0 and len(op["args"])==1:
                visit(fn,op["dst"],path,seen|{(fn,reg)})
            elif op.get("mode")=="direct":
                target = op["target"]
                formal = functions[target]["inputs"][k]
                if formal["bits"]!=slot["bits"] or formal["reg"]!=k+1:
                    raise ValueError("Misbound decision argument")
                step.update(callee=op["callee"],entry=functions[target]["entry"])
                visit(target,formal["reg"],path,seen|{(fn,reg)})
            else:
                raise ValueError(f"Untracked comparator operand at {op['pc']}")
    visit(origin,instruction["dst"],[],set())
    return dict(owner=functions[origin]["entry"],call=compare,load=load,
                location=instruction.get("location"),routes=walked)


def emit(report, functions, code, compare):
    flow=routes(functions, code, compare)
    def chain(steps):
        return "::".join(f"(hop {s['pc']} {s['slot']}%nat)" for s in steps)+"::nil"
    paths="::\n ".join("("+chain(path)+")" for path in flow["routes"])+"::nil"
    with (report/"Generated.v").open("a") as out:
        out.write(f"""
Require Import Routing.
Local Open Scope uint63_scope.
Definition capturedMode:=fanout {flow['call']} {flow['owner']} {flow['load']}
 ({paths}).
Local Close Scope uint63_scope.
""")
    (report/"mode-flow.json").write_text(json.dumps(flow,indent=2)+"\n")
