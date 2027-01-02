"""After generation only. Compare a previous location inventory with a checked report."""
import collections
import hashlib
import gzip
import json
import re
import resource
import shutil
import subprocess
import sys
from pathlib import Path
if len(sys.argv)!=4:
    sys.exit("usage: reconcile.py old/primitives.json new/report separate-output-dir")
old,report,destination=(Path(a).resolve() for a in sys.argv[1:])
if destination==report or report in destination.parents or old.parent==destination:
    raise ValueError("Keep audit and proof artifacts separate")
manifest=json.loads((report/"manifest.json").read_text())
for name,digest in manifest["outputs"].items():
    if hashlib.sha256((report/name).read_bytes()).hexdigest()!=digest:
        raise ValueError(f"Unverified output {name}")
initial=json.loads(old.read_text())
current=json.loads((report/'endpoints.json').read_text())
def key(r):
    return (r["side"],r["block"],r["offset"])
lookup={key(r):r for r in current}
if not initial or len(lookup)!=len(current) or len({key(r) for r in initial})!=len(initial):
    raise ValueError("duplicate site")
matched=[]
counts=collections.Counter()
for before in initial:
    r=lookup[key(before)]
    if before["op"]!=r["op"] or not (r["source"]==before["source"] or
            (before["source"] and r["source"].endswith('/'+before["source"]))):
        raise ValueError((before,r))
    matched.append(dict(previous=before,actual=r))
    counts[r["transfer"]]+=1
# A resolved call may still enter unlifted code. Propagate the first
# suspension along direct call edges. This is a static diagnostic only.
fields={}
needed={m["actual"]["pc"] for m in matched}
parents=collections.defaultdict(list)
calls={}
stops={}
with gzip.open(report/"ir.jsonl.gz","rt") as stream:
    for line in stream:
        r=json.loads(line)
        if "function" in r:
            parent=r["function"]
        elif "op" in r:
            op=r["reduction"]["op"]
            if r["pc"] in needed:
                fields[r["pc"]]=r["reduction"]["fields"]
            if op=="suspend":
                stops.setdefault(parent,r["pc"])
            if op in ("call","invoke"):
                parents[r["target"]].append(parent)
                calls[r["pc"]]=r["target"]
work=collections.deque(stops)
while work:
    child=work.popleft()
    for owner in parents[child]:
        if owner not in stops:
            stops[owner]=stops[child]
            work.append(owner)
nested=0
for match in matched:
    ins=match["actual"]
    if ins["pc"] in calls:
        match["reachable_in_direct_call_graph"]=stops.get(calls[ins["pc"]])
        if match["reachable_in_direct_call_graph"] is not None:
            nested+=1
print(nested,"direct calls have a static path to untranslated code")
destination.mkdir(parents=True,exist_ok=False)
(destination/"mapping.json").write_text(json.dumps(matched,indent=1)+"\n")
(destination/"counts.json").write_text(json.dumps(counts,indent=1)+"\n")
print(len(matched),dict(counts))
# Re-decode the selected PCs in Rocq. No PC list is an input to NativeCodec.
tags=json.loads((report/"opcodes.json").read_text())
entries=bytearray()
for r in sorted((m["actual"] for m in matched),key=lambda r:r["pc"]):
    data=fields[r["pc"]]
    for n in (r["pc"],tags[r["transfer"]],len(data),*data):
        if not 0<=n<1<<32:
            raise ValueError("out of range")
        # Independent fixed-width encoding, unlike the varint program.
        entries.extend(40+((n>>(5*i))&31) for i in range(7))
terms=["From Corelib Require Import Numbers.Cyclic.Int63.PrimInt63 Strings.PrimString.",
       "Require Import Code NativeCodec.",
       "Local Open Scope uint63_scope.",
       'Definition locations:PrimString.string:="'+entries.decode('ascii')+'"%pstring.',
       "Definition tagNumber (v:Tag):Id:=match v with"]
terms.extend(f"| Op_{name}=>{tag}" for name,tag in tags.items()
             if name!="invalid")
terms.extend(["| _=>0 end.",
    "Definition word pos:=offset locations pos 7%nat.",
    "Fixpoint flat (a:list Arg):list Id:=match a with nil=>nil",
    " | h::r=>kind h::bits h::lo h::hi h::flat r end.",
    "Fixpoint equal pos (xs:list Id) n:=match xs with",
    " | nil=>I.eqb n 0",
    " | h::r=>if I.eqb h (word pos) then equal (I.add pos 7) r (I.sub n 1) else false end.",
    "Fixpoint reads (k:nat) (base:Id):bool:=match k with",
    " | O=>I.eqb base (PrimString.length locations)",
    " | S n=>match fetch image (word base) with",
    "   | None=>false",
    "   | Some op=>let size:=word (I.add base 14) in",
    "     let start:=I.add base 21 in",
    "     let data:=block op::dst op::width op::x op::y op::z op::flat (args op) in",
    "     if andb (I.eqb (tagNumber (opcode op)) (word (I.add base 7)))",
    "             (equal start data size) then reads n (I.add start (I.mul 7 size))",
    "     else false end end.",
    f"Eval vm_compute in reads {len(matched)}%nat 0."])
(destination/"Inventory.v").write_text("\n".join(terms)+"\n")
for module in ("Code","Memory","Semantics","Contracts","NativeCodec"):
    shutil.copyfile(report/(module+".v"),destination/(module+".v"))
soft,hard=resource.getrlimit(resource.RLIMIT_STACK)
if soft!=resource.RLIM_INFINITY:
    goal=max(soft,128*1024*1024)
    resource.setrlimit(resource.RLIMIT_STACK,(goal if hard==resource.RLIM_INFINITY else min(hard,goal),hard))
with (destination/"compile.log").open("w") as log:
    for module in ("Code","Memory","Semantics","Contracts","NativeCodec","Inventory"):
        subprocess.run(["rocq","compile","-q",module+".v"],cwd=destination,
                       stdout=log,stderr=subprocess.STDOUT,check=True)
# This is a post-derivation check, not a separate theorem in the library.
result=re.findall(r"^\s*= (true|false)\s*:\s*bool\s*$",
                  (destination/"compile.log").read_text(),re.MULTILINE)
if result!=["true"]:
    raise ValueError("Location, tag or argument discrepancy in the decoded image")
with (destination/"kernel.log").open("w") as log:
    subprocess.run(["rocq","check","-o","-silent","Inventory"],cwd=destination,
                   stdout=log,stderr=subprocess.STDOUT,check=True)
def context(path):
    return sorted(s.strip() for s in path.read_text().splitlines() if s.strip())
if context(destination/"kernel.log")!=context(report/"corelib.log"):
    raise ValueError("Unexpected trusted context")
for pattern in ("*.glob","*.vo",".*.aux"):
    for f in destination.glob(pattern):
        f.unlink()
print("Rocq decoded matching instruction tags and fields. Suspended locations remain open.")
