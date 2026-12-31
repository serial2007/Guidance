"""Inspect checked Rocq proof terms. No tactic source parsing, no test inputs.

An edge means a kernel constant was referenced, not that two contracts
are semantically equivalent. Paths through definitions remain in JSON.
"""
import csv
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = "BodyProjection.index_at_every_callback"


def extract(out, modules):
    runtime = Path(subprocess.check_output(["ocamlfind", "query", "rocq-runtime"], text=True).strip())
    plugin = out / "proofgraph"
    plugin.mkdir(exist_ok=True)
    shutil.copyfile(HERE / "proofgraph.ml", plugin / "proofgraph.ml")
    (plugin / "META").write_text('plugin(native) = "proofgraph.cmxs"\n')
    includes = [arg for d in sorted(runtime.iterdir()) if d.is_dir() for arg in ("-I", str(d))]
    subprocess.run(["ocamlopt", "-rectypes", "-shared", *includes,
                    "-o", "proofgraph.cmxs", "proofgraph.ml"], check=True, cwd=plugin)
    (out / "modules.txt").write_text("".join(name+"\n" for name in modules))
    (out / "AuditGraph.v").write_text("".join(f"Require {name}.\n" for name in modules) +
                                      'Declare ML Module "proofgraph".\nGuidanceProofGraph.\n')
    env = dict(os.environ)
    env["OCAMLPATH"] = os.pathsep.join(filter(None, [str(out), env.get("OCAMLPATH")]))
    subprocess.run(["rocq", "compile", "-q", "AuditGraph.v"], env=env, check=True, cwd=out)


def load_terms(out, modules):
    proofs = {}
    for name in modules:
        raw = (out / (name+".v")).read_bytes()
        for line in (out / (name+".glob")).read_text().splitlines():
            if not line.startswith("prf "):
                continue
            _, span, namespace, ident = line.split()
            path = ".".join(x for x in (name, namespace, ident) if x != "<>")
            start = int(span.split(":")[0])
            if path in proofs:
                raise ValueError("duplicate theorem "+path)
            proofs[path] = {"line": raw.count(b"\n", 0, start)+1, "module":name}
    constants = {}
    def names(text):
        return text.split(",") if text else []
    def clean(text):
        return re.sub(" +"," ",text).strip()
    with (out / "constants.tsv").open() as rows:
        for row in rows:
            key, prop, status, ty, body, spec, premises, conclusion, params = row.rstrip("\n").split("\t")
            constants[key] = {"type":names(ty), "body":names(body), "status":status}
            if key in proofs:
                if prop != "true" or status != "body":
                    raise ValueError("unreadable proof "+key)
                proofs[key].update(statement=clean(spec), conclusion=clean(conclusion),
                    premises=[clean(p) for p in premises.split(chr(31)) if p],
                    parameters=[clean(p) for p in params.split(chr(31)) if p])
    missing = proofs.keys() - constants.keys()
    if missing:
        raise ValueError(sorted(missing))
    return proofs, constants


def connect(proofs, constants):
    def follow(start):
        seen, pending = set(), list(start)
        while pending:
            key = pending.pop()
            if key in seen or key not in constants:
                continue
            seen.add(key)
            if key not in proofs:
                pending.extend(constants[key]["type"])
                pending.extend(constants[key]["body"])
        return sorted(seen & proofs.keys())
    for key, entry in proofs.items():
        term = constants[key]
        entry.update(inType=follow(term["type"]), inBody=follow(term["body"]), users=[])
        entry["needs"] = sorted(set(entry["inBody"] + entry["inType"]))
    for key, entry in proofs.items():
        for other in entry["needs"]:
            proofs[other]["users"].append(key)
    def closure(start):
        seen, pending = set(), [start]
        while pending:
            key = pending.pop()
            if key not in seen:
                seen.add(key)
                pending.extend(proofs[key]["needs"])
        return seen
    reach = closure(ROOT)
    for key, entry in proofs.items():
        entry["users"].sort()
        entry.update(inRoot=key in reach, closure=len(closure(key)))
    return reach


def publish(out, modules, dest):
    proofs, constants = load_terms(out, modules)
    reach = connect(proofs, constants)
    package = {"root":ROOT, "proofs":proofs, "modules":sorted(modules),
               "constants":constants, "reachable":len(reach)}
    dest.mkdir(parents=True,exist_ok=True)
    (dest/"proofs.json").write_text(json.dumps(package,ensure_ascii=False,sort_keys=True))
    # Each cited proof precedes its users. The raw JSON also keeps the
    # distinction between references from types and proof bodies.
    order = TopologicalSorter({k:proofs[k]["needs"] for k in sorted(proofs)}).static_order()
    with (dest/"derivation.csv").open("w",encoding="utf-8-sig",newline="") as f:
        writer = csv.writer(f)
        writer.writerow(["推导顺序","定理","源码位置","显式前提","结论","依赖的命名证明","被引用于","统一入口链内","完整声明","全称参数与类型"])
        for rank, key in enumerate(order,1):
            item = proofs[key]
            writer.writerow([rank,key,f'{item["module"]}.v#L{item["line"]}',
                "\n".join(item["premises"]),item["conclusion"],"\n".join(item["needs"]),
                "\n".join(item["users"]),"是" if item["inRoot"] else "否",item["statement"],"\n".join(item["parameters"])])
    # Only the theorem projection is needed by the interactive view.
    del package["constants"]
    data = json.dumps(package,ensure_ascii=False,sort_keys=True).replace("<",r"\u003c")
    page = (HERE/"report.html").read_text().replace("/*PROOF_DATA*/", data)
    (dest/"proofs.html").write_text(page)
    print(f"Indexed {len(proofs)} named proofs over {len(constants)} project constants, "
          f"{len(reach)} in the selected closure including its root.")


def generate(out, modules, dest):
    extract(out, modules)
    publish(out, modules, dest)
