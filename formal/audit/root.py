"""Trace checked proof bodies back to one statement, including opaque Qed terms.
A Require, a type occurrence or a successful local compilation is insufficient.
This module never changes a source file or a proof term."""
from collections import deque
from pathlib import Path
import json


def inventory(folder,modules):
    found={}
    # Include proof-valued aliases declared with Definition. Induction
    # schemes, generated projections and programs returning data are not
    # separate theorem declarations.
    prop=set()
    with (folder/"constants.tsv").open() as stream:
        for line in stream:
            k,is_prop,kind=line.split("\t",3)[:3]
            if is_prop=="true" and kind=="body":
                prop.add(k)
    for module in modules:
        source=(folder/(module+".v")).read_bytes()
        for row in (folder/(module+".glob")).read_text().splitlines():
            if row.startswith(("prf ","def ")):
                _,span,ns,name=row.split()
                ident=".".join(v for v in (module,ns,name) if v!="<>")
                if row.startswith("def ") and ident not in prop:
                    continue
                if ident in found:
                    raise ValueError(f"duplicate theorem {ident}")
                i=int(span.split(":")[0])
                found[ident]={"module":module,"line":1+source.count(b"\n",0,i),"offset":i}
    return found


def dependencies(folder):
    bodies={}
    with (folder/"constants.tsv").open() as stream:
        for row in stream:
            name,_,kind,_,body,*_=row.rstrip("\n").split("\t")
            if name in bodies or kind not in {"body","inductive","constructor"}:
                raise ValueError(f"unknown kernel declaration {name} ({kind})")
            bodies[name]=body.split(",") if body else []
    return bodies


def traverse(edges,root):
    origin={root:None}
    queue=deque([root])
    while queue:
        here=queue.popleft()
        for target in edges[here]:
            if target in edges and target not in origin:
                queue.append(target)
                origin[target]=here
    return origin


def audit(folder,modules,root):
    proofs=inventory(folder,modules)
    bodies=dependencies(folder)
    absent=(set(proofs)|{root})-bodies.keys()
    if absent or root not in proofs:
        raise ValueError(f"unreadable theorem, missing root or stale inventory {root} {sorted(absent)}")
    origin=traverse(bodies,root)
    def immediate(key):
        pending=list(bodies[key])
        seen=set()
        while pending:
            item=pending.pop()
            if item not in bodies or item in seen:
                continue
            seen.add(item)
            if item not in proofs:
                pending.extend(bodies[item])
        return sorted(seen & proofs.keys())
    graph={key:immediate(key) for key in proofs}
    active=sorted(proofs.keys()&origin.keys())
    missing=sorted(proofs.keys()-origin.keys())
    roots=sorted(set(missing).difference(*(graph[k] for k in missing)))
    for name,record in proofs.items():
        record["usedByRoot"]=name in origin
        record["dependencies"]=graph[name]
    routes={key:origin[key] for key in sorted(origin)}
    return dict(root=root,connected=active,disconnected=missing,branchTips=roots,
                nodes=proofs,predecessor=routes)


def enforce(data,path=None):
    if path is not None:
        Path(path).write_text(json.dumps(data,ensure_ascii=False,indent=1)+"\n")
    size=len(data["nodes"])
    if data["disconnected"]:
        raise RuntimeError(f"{data['root']}: {len(data['disconnected'])}/{size} theorems outside the proof body; "
                           f"{len(data['branchTips'])} disconnected tips. First: {data['branchTips'][:6]}")
    print(f"Proof-body coverage for {data['root']}: {size}/{size}",flush=True)

ROOT = "Root.round_trip"


def compose(repo, out, files, build):
    """Compile the *same* verifier inputs in the session library namespace.
    Keep both kernel checks: the legacy closure cannot introduce a primitive,
    and the combined proof can use only the declared Corelib baseline."""
    import hashlib
    import shutil
    import subprocess
    from collections import Counter
    build=Path(build).resolve()
    report=build/"report"
    status=json.loads((build/"verification.json").read_text())
    if status["status"]!="derived":
        raise RuntimeError("The application image is incomplete")
    manifest=json.loads((report/"manifest.json").read_text())
    def digest(p):
        with p.open("rb") as stream:
            return hashlib.file_digest(stream,"sha256").hexdigest()
    for root,group in ((repo,"inputs"),(report,"outputs"),(repo,"translation_units")):
        for filename,proof_hash in manifest[group].items():
            if digest(root/filename)!=proof_hash:
                raise RuntimeError(f"Stale compiled image input: {filename}")
    if json.loads((repo/"verification/trust.json").read_text())!=manifest["external_axioms"]:
        raise RuntimeError("The external contracts changed during capture")
    order=manifest["proof_order"]
    modules=order+["Root.v"]
    known={p.name for p in (repo/"verification").glob("*.v")}|{"Generated.v","NativeCodec.v"}
    if set(modules)!=known or len(set(modules))!=len(modules):
        raise RuntimeError("The proof order omits a verification module or contains duplicates")
    if set(files)!={p.stem for p in out.glob("*.v") if p.name!="Independence.v"}:
        raise RuntimeError("The application proof inventory does not match the session modules")
    for f in modules:
        src=(repo/"verification" if f=="Root.v" else report)/f
        if (out/f).exists():
            raise RuntimeError("Proof module collision: "+f)
        if (repo/"verification"/f).exists() and digest(src)!=digest(repo/"verification"/f):
            raise RuntimeError("Stale verification module: "+f)
        shutil.copyfile(src,out/f)
        with (out/"combined.log").open("ab") as log:
            r=subprocess.run(["rocq","compile","-q",f],cwd=out,stdout=log,stderr=subprocess.STDOUT)
        if r.returncode:
            raise RuntimeError(f"Error compiling {f}\n"+(out/"combined.log").read_text()[-1200:])
    library=files+[Path(f).stem for f in modules]
    with (out/"root-kernel.log").open("w") as log:
        subprocess.run(["rocq","check","-silent","-o",*library],cwd=out,
                       stdout=log,stderr=subprocess.STDOUT,check=True)
    def context(p):
        return Counter(s.strip() for s in p.read_text().splitlines() if s.strip())
    if context(out/"root-kernel.log")!=context(report/"corelib.log"):
        raise RuntimeError("Additional trusted axioms in the assembled proof")
    return library


def scope_report(log, report):
    """Publish scope changes only from reductions of the assembled root."""
    import re
    import hashlib

    expression, = re.findall(r"^\s*= scopes ([\s()\d,:\[\]]+?)\s*: Scopes\s*$", log, re.M)
    # The printer omits parentheses around an empty list. Require nine
    # complete streams, including the list of directed predecessor edges.
    values = []
    for _ in range(9):
        item = re.match(r"\s*(\[\s*\]|\((?:[\d,:\s()]*)\[\s*\]\))", expression)
        if not item:
            raise ValueError("Incomplete scope projection")
        values.append(item[1].strip("() \n"))
        expression = expression[item.end():]
    if expression.strip():
        raise ValueError("Extra terms in scope projection")
    def ids(s):
        if not re.fullmatch(r"(?:\d+\s*::\s*)*\[\s*\]", s):
            raise ValueError("Malformed scope list")
        return list(map(int, re.findall(r"\d+", s)))
    universal, residual, actual, rest, joined, measured, canonical, typed = (
        ids(values[i]) for i in (0, 1, 2, 3, 5, 6, 7, 8))
    links = values[4]
    pairs = [tuple(map(int, p)) for p in re.findall(r"(\d+),\s*(\d+)", links)]
    if len(pairs) != links.count("::") or links.count(",") != len(pairs):
        raise ValueError("Incomplete implication in scope projection")
    raw = (report/"G.json").read_bytes()
    graph = json.loads(raw)
    if (residual != [item["index"] for item in graph["members"]] or
            universal != [item["index"] for item in graph["established"]]):
        raise ValueError("Different root and verifier reductions")
    def partition(done, remaining):
        if (sorted(remaining+done) != sorted(residual) or
                remaining != [i for i in residual if i not in done]):
            raise ValueError("A conditional reduction changed its original scope")
    partition(actual, rest)
    partition([a for a, _ in pairs], joined)
    for a, b in pairs:
        if b not in joined or residual.index(b) >= residual.index(a):
            raise ValueError("Dependency did not retain its earlier premise")
    if canonical != [i for i in joined if i in rest]:
        raise ValueError("Entry specialization lost a joint obligation")
    if typed != [i for i in residual if i in typed]:
        raise ValueError("Typed lookup for absent or repeated formula")
    if measured != [i for i in residual if i in measured]:
        raise ValueError("Observation rule did not originate at a residual")
    return dict(frontier=hashlib.sha256(raw).hexdigest(), global_proved=universal,
                global_remaining=residual, physical_entry=dict(proved=actual, remaining=rest),
                joint_reads=dict(implied_by=pairs, remaining=joined),
                recording_queries=measured, observed_display=canonical, native_queries=typed)


def review(repo, out, files, build, destination):
    from . import report
    library=compose(repo,out,files,build)
    report.extract(out,library)
    result=audit(out,library,ROOT)
    destination.mkdir(parents=True,exist_ok=True)
    import shutil
    shutil.copyfile(out/"root-kernel.log",destination/"root-kernel.log")
    enforce(result,destination/"root-coverage.json")
    scopes = scope_report((out/"combined.log").read_text(), Path(build)/"report")
    (destination/"proof-scopes.json").write_text(json.dumps(scopes, indent=2)+"\n")
    return library
