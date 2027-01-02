"""Independent inventory of production users. No object from the synthetic
entry unit is part of the reference list from the real linker inputs."""
from collections import Counter
import json
import subprocess


def users(tool,units,loop):
    paths=[u["path"]+".front.bc" for u in units]
    def scan(names):
        txt=subprocess.check_output([tool,"--surface",*paths],input="\n".join(names),text=True)
        rows=[json.loads(s) for s in txt.splitlines()]
        for r in rows:
            if r["escaped"] or not r["sret"] or not r["void"]:
                raise RuntimeError("Unexpected address use or structural return ABI "+r["symbol"])
        if Counter(r["symbol"] for r in rows if r["defined"])!=Counter(names):
            raise RuntimeError("Missing or ambiguous structural result definition")
        return rows
    providers=scan([loop])
    names=sorted({c["caller"] for row in providers for c in row["calls"]})
    if not names:
        raise RuntimeError("No production users of the shared writer")
    return names,scan(names)


def bind(report,graph,root,inventory,initial):
    # Capture where each instruction entered the proof image. Membership
    # in the forward closure does not on its own imply runtime reachability.
    closure=set()
    for line in initial.open():
        if '"function":' in line:
            item=json.loads(line)
            if 'function' in item:
                closure.add(item['symbol'])
    names={r["symbol"] for r in inventory}
    calls={}
    before=Counter((c["caller"],r["symbol"],c["source"],c["invoke"])
                   for r in inventory for c in r["calls"])
    for line in graph.open():
        row=json.loads(line)
        if "function" in row:
            fn=row["symbol"]
        if row.get("mode")=="direct" and row.get("callee") in names:
            if fn==root:
                raise RuntimeError("Composed root is bypassing production writeback")
            site=(fn,row["callee"],row["location"],row["op"]=="invoke")
            if row.get("sret")!=0:
                raise RuntimeError(f"Result pointer not in the proven slot at {site}")
            calls.setdefault(site,[]).append(row)
    if Counter({s:len(rows) for s,rows in calls.items()})!=before:
        raise RuntimeError("Direct uses in the compiled closure differ from production")
    sites=[]
    for (symbol,callee,source,unwind),records in sorted(calls.items()):
        for row in records:
            sites.append(dict(caller=symbol,callee=callee,source=source,invoke=unwind,pc=row["pc"],
                              args=row["args"],target=row["target"],next=row["next"],
                              forward=symbol in closure))
    (report/"callers.json").write_text(json.dumps(sites,indent=1)+"\n")
    return sites
