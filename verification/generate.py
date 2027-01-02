"""From linked SSA to a closed graph, and from its two types to an inverse.

No examples, user-supplied gap list, business predicates or old lemma
inventory enter this generator. Composition.v checks the computed index.
"""
import json
from pathlib import Path


def number(n):
    n = int(n)
    if n < 0:
        raise ValueError(n)
    if n == 0:
        return "N0"
    result = "xH"
    for bit in bin(n)[3:]:
        result = ("(xO " if bit == "0" else "(xI ") + result + ")"
    return "(Npos " + result + ")"


def seq(values):
    items = list(values)
    return "(" + "::".join([*items, "nil"]) + ")"


def operand(v):
    if "reg" in v:
        return "(reg " + number(v["reg"]) + ")"
    if not 0 <= int(v["bits"]) < 1 << v["width"]:
        raise ValueError(v)
    return "(bits " + number(v["bits"]) + ")"


def instruction(i):
    op, s = i["operation"], i["ssa"]
    args = list(map(operand, s["operands"]))
    target = number(s["id"])
    if op == "phi":
        pairs = seq(f"({number(k)}, {v})" for k,v in zip(s["incoming"],args,strict=True))
        return f"Merge {target} {pairs}"
    if op == "select" and "select i1 " in i["ir"]:
        cond,yes,no = args
        return f"Select {target} {cond} {yes} {no}"
    if op == "icmp" and s.get("predicate") in ("eq","ne"):
        a,b = args
        same = "true" if s["predicate"] == "eq" else "false"
        return f"Compare {target} {same} {a} {b}"
    if op == "br":
        if not args:
            return "Advance"
        cond, = args
        return f"Branch {cond}"
    if op == "switch":
        cond, = args
        cases = seq(number(v["bits"]) for v in s["cases"])
        return f"Dispatch {cond} {cases}"
    if op == "ret" and not args:
        return "Finish"
    return f"Primitive {number(s['op'])} {target} {seq(args)}"


def propagate(blocks):
    """Backward least fixed point over the CFG, no trace unrolling."""
    from collections import deque
    predecessors = [[] for _ in blocks]
    for block in blocks:
        for target in block["successors"]:
            predecessors[target].append(block["rank"])
    pending = deque(b["rank"] for b in blocks if b["exit"])
    needed, marked = set(), set()
    while pending:
        i = pending.popleft()
        if blocks[i]["cut"]:
            marked.add(i)
        elif i not in needed:
            needed.add(i)
            pending.extend(predecessors[i])
    return sorted(needed), marked


def generate(ir, directory):
    terms = ["From Corelib Require Import Lists.ListDef Numbers.BinNums.",
             "Require Import SSA Composition Locality."]
    cuts = []
    primitives = []
    labels = ["ProducerDomain"]
    for side, name, tag in [("encode","writer","ReaderDomain"),("decode","reader","Fibre")]:
        data = ir[side]
        blocks = data["blocks"]
        if not blocks:
            raise ValueError(f"missing {side} body")
        needed, marked = propagate(blocks)
        names, selected = [], []
        if 0 in needed:
            selected.append(f"({number(0)},0)")
            labels.append(f"({tag} ({number(0)},0))")
            cuts.append(dict(side=side,block=0,offset=0,kind=tag,source="",ir="entry, no later contact"))
        for rank,b in enumerate(blocks):
            inst = b["instructions"]
            succ = b["successors"]
            if b["rank"]!=rank or not inst or any(k<0 or k>=len(blocks) for k in succ):
                raise ValueError((side,rank,"invalid CFG"))
            if b["exit"] != (inst[-1]["operation"]=="ret") or (b["exit"] and succ):
                raise ValueError((side,rank,"invalid return"))
            code = []
            contacts = []
            for offset,i in enumerate(inst):
                op = instruction(i)
                code.append("("+op+")")
                if i["channel"]:
                    contacts.append(offset)
                if op.startswith("Primitive "):
                    primitives.append({"side":side,"block":rank,"offset":offset,
                        "source":i["source"],"op":i["operation"],"callee":i.get("callee","")})
            if bool(contacts) != b["cut"]:
                raise ValueError("inconsistent contact summary")
            terminal = str(b["exit"]).lower()
            contact = f"(Some {contacts[-1]})" if contacts else "None"
            key = f"{name}_{rank}"
            names.append(key)
            terms.append(f"Definition {key}:=node {number(rank)} {seq(code)} {contact} "
                         f"{terminal} {seq(number(v) for v in succ)}.")
            if rank in marked:
                offset=contacts[-1]
                selected.append(f"({number(rank)}, {offset})")
                step=inst[offset]
                labels.append(f"({tag} ({number(rank)}, {offset}))")
                cuts.append(dict(side=side,block=rank,offset=offset,kind=tag,
                                 source=step["source"],ir=step["ir"].strip()))
        terms.append(f"Definition {name}:Program:={seq(names)}.")
        site_terms=[f"({number(x['block'])}, {x['offset']})" for x in primitives if x["side"]==side]
        groups=[seq(site_terms[i:i+80]) for i in range(0,len(site_terms),80)]
        terms.append(f"Definition {name}_domain:list Site:=" + "++".join(groups or ["nil"]) + ".")
        terms.append(f"Theorem {name}_index:domain {name}={name}_domain. Proof. vm_compute. reflexivity. Qed.")
        terms.append(f"""Theorem {name}_support {{A B:Type}} (m:Machine A B) a b addr s previous exit_ answer:
 same m a b {name}_domain ->
 (Flow {name} m a addr s previous exit_ answer <->Flow {name} m b addr s previous exit_ answer).
Proof. rewrite <-{name}_index. apply all_lengths. Qed.
Print Assumptions {name}_support.""")
        require = seq(f"({number(k)},0)" for k in needed)
        terms.extend([f"Definition {name}_cut:=boundary (fun i=>listed (i,0) {require}) {seq(selected)}.",
                      f"Theorem {name}_edges: checked {name} {name}_cut=true.",
                      "Proof. vm_compute. reflexivity. Qed."])
    terms.append(f"Definition residuals:list Gap:={seq(labels)}.")
    terms.append("""
Theorem generated_index:remaining writer_cut reader_cut=residuals.
Proof. vm_compute. reflexivity. Qed.
Section Codec.
Context {D W:Type} (encode:Machine D W) (decode:Machine W D).
Theorem coverage:
 target writer reader encode decode <->
 forall g,member g residuals ->obligation writer reader encode decode g.
Proof. rewrite <-generated_index. exact (exact_cover _ _ _ _ _ _ writer_edges reader_edges). Qed.
Theorem counterexample_location (X:Type) (C:X->D) x:
 violation writer reader encode decode (C x) ->
 exists g, Failure writer reader encode decode (C x) g /\\ member g residuals /\\
           ~obligation writer reader encode decode g.
Proof. rewrite <-generated_index. apply (locate _ _ _ _ _ _ writer_edges reader_edges). Qed.
End Codec.
Print Assumptions coverage.
Print Assumptions counterexample_location.
""")
    (directory/"NativeCodec.v").write_text("\n".join(terms))
    (directory/"primitives.json").write_text(json.dumps(primitives,indent=1)+"\n")
    result = [{"side":"encode","kind":"ProducerDomain",
               "symbol":ir["encode"]["symbol"],"block":0}, *cuts]
    (directory/"residuals.json").write_text(json.dumps(result,indent=1)+"\n")
    return result, primitives
