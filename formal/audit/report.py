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
ROOT = "IntentTrace.from_open"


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
            if key in constants or status not in ("body", "inductive", "constructor"):
                raise ValueError(("duplicate or unaccounted declaration", key, status))
            constants[key] = {"type":names(ty), "body":names(body), "status":status}
            if status != "body":
                constants[key]["signature"] = clean(spec)
            if key in proofs:
                if prop != "true" or status != "body":
                    raise ValueError("unreadable proof "+key)
                proofs[key].update(statement=clean(spec), conclusion=clean(conclusion),
                    premises=[clean(p) for p in premises.split(chr(31)) if p],
                    parameters=[clean(p) for p in params.split(chr(31)) if p])
    missing = proofs.keys() - constants.keys()
    if missing:
        raise ValueError(sorted(missing))
    read_contracts(out, proofs, constants)
    return proofs, constants


def read_contracts(out, proofs, constants):
    """Index binder and actual-argument occurrences, not inferred obligations."""
    def parts(text):
        return text.split(",") if text else []

    outer = {}
    with (out/"binders.tsv").open() as f:
        for line in f:
            name, side, area, path, kind, mode, var, domain, refs = line.rstrip("\n").split("\t")
            slot = dict(side=side, area=area, path=path, kind=kind, mode=mode, name=var,
                        domain=re.sub(" +", " ", domain).strip(), refs=parts(refs))
            constants[name].setdefault("binders", []).append(slot)
            if area == "outer":
                outer[name, int(path[1:])] = slot
    with (out/"applications.tsv").open() as f:
        for line in f:
            owner, path, target, size, pos, kind, form, term, free, refs = line.rstrip("\n").split("\t")
            slot = outer[target, int(pos)]
            if slot["kind"] != kind or (int(pos) > int(size)) != (form == "pending"):
                raise ValueError(("inconsistent argument", owner, target, pos))
            use = dict(path=path, target=target, arity=int(size), position=int(pos), kind=kind,
                       mode=slot["mode"], form=form, term=re.sub(" +", " ", term).strip(),
                       free=parts(free), refs=parts(refs))
            constants[owner].setdefault("arguments", []).append(use)
    # Do not silently drop aliases, constructor fields, predicate bodies
    # or terms that lack a vernacular theorem name from the machine output.
    for key, proof in proofs.items():
        slots = constants[key].get("binders", [])
        if [s["domain"] for s in slots if s["kind"] == "premise" and
                s["area"] == "outer"] != proof["premises"]:
            raise ValueError(("inconsistent theorem telescope", key))
        proof["nested"] = [s for s in slots if s["area"] != "outer" and
                           s["kind"] in ("premise", "function", "proposition")]
        proof["implicit"] = [s for s in slots if s["mode"] in ("mixed", "implicit")]
        proof["arguments"] = constants[key].get("arguments", [])


def interfaces(out, constants):
    """Trace functions and predicates through records without creating
    spurious proof-use edges from a type to all of its constructors."""
    index = {}
    children = {}
    with (out/"contracts.tsv").open() as terms:
        for line in terms:
            key, kind, parent, body = line.rstrip("\n").split("\t")
            if key in index or key not in constants:
                raise ValueError(("unbound interface", key))
            entry = constants[key]
            if kind == "constructor":
                if constants[parent]["status"] != "inductive" or entry["status"] != kind:
                    raise ValueError(("invalid constructor parent", key, parent))
                entry["parent"] = parent
                # Enumerations with nullary constructors carry no inputs.
                if not entry.get("binders"):
                    continue
                children.setdefault(parent, []).append(key)
            index[key] = dict(kind=kind, parent=parent, expression=re.sub(" +", " ", body).strip())
    for parent, names in children.items():
        constants[parent]["fieldsOf"] = sorted(names)
    return index


def contract_paths(constants, contracts, proofs):
    # Only the declared input types and the contract terms can introduce
    # fields here. Following arbitrary code dependencies would confuse a
    # caller's own assumptions with assumptions used by an implementation.
    def linked(root):
        seen = set()
        todo = list(constants[root]["type"])
        while todo:
            k = todo.pop()
            if k in seen or k not in constants or k in proofs:
                continue
            seen.add(k)
            entry = constants[k]
            todo.extend(entry.get("fieldsOf", []))
            if k in contracts:
                todo.extend(entry["type"])
                todo.extend(entry["body"])
        return sorted(seen & contracts.keys())

    for k, proof in proofs.items():
        proof["contracts"] = linked(k)


def contracts_csv(dest, constants):
    with (dest/"binders.csv").open("w", encoding="utf-8-sig", newline="") as f:
        table = csv.writer(f)
        table.writerow(["声明", "类别", "位置", "上下文", "路径", "参数类别", "隐式设置",
                        "名称", "参数类型", "引用"])
        for key, entry in sorted(constants.items()):
            for s in entry.get("binders", []):
                table.writerow([key, entry["status"], s["side"], s["area"], s["path"], s["kind"],
                                s["mode"], s["name"], s["domain"], "\n".join(s["refs"])])
    with (dest/"applications.csv").open("w", encoding="utf-8-sig", newline="") as f:
        table = csv.writer(f)
        table.writerow(["使用者", "证明项路径", "使用的声明", "实参数量", "位置", "参数类别", "隐式设置",
                        "证据形式", "实际传入项", "局部绑定", "引用"])
        for key, entry in sorted(constants.items()):
            for a in entry.get("arguments", []):
                table.writerow([key, a["path"], a["target"], a["arity"], a["position"], a["kind"],
                                a["mode"], a["form"], a["term"], "\n".join(a["free"]), "\n".join(a["refs"])])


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
    contracts = interfaces(out, constants)
    contract_paths(constants, contracts, proofs)
    package = {"contracts":contracts, "root":ROOT, "proofs":proofs, "modules":sorted(modules),
               "constants":constants, "reachable":len(reach)}
    dest.mkdir(parents=True,exist_ok=True)
    contracts_csv(dest, constants)
    with (dest/"interfaces.csv").open("w", encoding="utf-8-sig", newline="") as f:
        table = csv.writer(f)
        table.writerow(["声明", "类别", "所属类型", "定义或构造器类型"])
        for key, item in sorted(contracts.items()):
            table.writerow([key, item["kind"], item["parent"], item["expression"]])
    shutil.copyfile(out/"kernel-context.txt", dest/"kernel-context.txt")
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
    print(f"Indexed {len(proofs)} named proofs over {len(constants)} project declarations, "
          f"{len(reach)} in the selected closure including its root.")


def generate(out, modules, dest):
    extract(out, modules)
    publish(out, modules, dest)
