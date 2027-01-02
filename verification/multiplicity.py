"""Find a bounded induction variable sharing its bound with a slice.
The proof computes the effect count on the actual instruction stream.
Additional effects, normal exits and exceptional exits are not assumed away."""
from collections import deque
import json
from production import one


def enclosing_loop(code, event):
    by_reg = {r["dst"]: r for r in code}
    by_pc = {r["pc"]: r for r in code}
    for branch in code:
        if branch["op"] != "br" or len(branch["next"]) != 2:
            continue
        cmp = by_reg.get(branch["args"][0].get("reg"))
        if not cmp or cmp.get("predicate") != "slt":
            continue
        index, bound = (by_reg.get(a.get("reg")) for a in cmp["args"])
        if not index or not bound or index["op"] != "phi" or len(index["args"]) != 2:
            continue
        if index["args"][0].get("int") != "0":
            continue
        tail = by_reg.get(index["args"][1].get("reg"))
        if not tail or tail["op"] != "add" or not tail.get("nsw"):
            continue
        if (tail["args"][0] != cmp["args"][0] or tail["args"][1].get("int") != "1"
            or index["incoming"][1] != tail["block"]
            or by_pc[tail["pc"]+1]["next"] != [index["pc"]]):
            continue
        body, leave = branch["next"]
        if not body <= event["pc"] < tail["pc"]:
            continue
        # Def-use chain from the exact same length register to the other
        # path. Allow neither another load nor a similar source expression.
        for n in code:
            if n["op"] != "sext" or n["args"] != [cmp["args"][1]]:
                continue
            for item in code:
                if (item.get("mode") == "qt" and "sret" in item and item["args"]
                    and item["args"][-1].get("reg") == n["dst"]):
                    target = item["args"][item["sret"]]
                    for sink in code:
                        if (sink.get("mode")=="qt" and target in sink["args"][1:]
                            and sink["args"][0]==event["args"][0] and sink["pc"]>item["pc"]):
                            yield dict(bound=bound,index=index,increment=tail,compare=cmp,
                                       branch=branch,start=body,leave=leave,event=event,
                                       extend=n,slice=item,sink=sink,back=by_pc[tail["pc"]+1])


def bind(report, fns, ir, metadata):
    freeze=one(r for r in ir[1] if r["pc"]==metadata["handoff"]["freeze"])
    paths={freeze["target"]:[freeze]}
    queue=deque(paths)
    matches=[]
    while queue:
        owner=queue.popleft()
        for r in ir[owner]:
            if r.get("mode")=="direct" and r["target"] not in paths:
                paths[r["target"]]=paths[owner]+[r]
                queue.append(r["target"])
            if r.get("mode")=="qt" and r["callee"].startswith("_ZN11QTextCursor11insertImageE"):
                matches.extend(dict(path=paths[owner],function=fns[owner]["symbol"],**x)
                               for x in enclosing_loop(ir[owner],r))
    loop=one(matches)
    (report/"multiplicity.json").write_text(json.dumps(loop,indent=1)+"\n")
    entry=loop["start"]
    halt=loop["increment"]["pc"]
    action=loop["event"]["pc"]
    # Count argument identities are pinned to the compiled body. Both
    # successors of each branch are reduced by Counted.tally in the kernel.
    with (report/"Generated.v").open("a") as out:
        out.write("Require Import Counted.\nModule Multiplicity.\nLocal Open Scope uint63_scope.\n")
        facts=[f"sourceTarget {r['pc']}=Some {fns[r['target']]['entry']}" for r in loop["path"]]
        for r in ("index","increment","compare","branch","back","extend","event","sink","slice"):
            row=loop[r]
            slot={"index":"phi","increment":"add","compare":"cmp_slt","branch":"br","back":"br",
                  "extend":"sext","event":"qt","sink":"qt","slice":"qt"}[r]
            facts.append(f"opAt {row['pc']}=Some Op_{slot}")
            for j,arg in enumerate(row["args"]):
                n=2*j+2 if slot=="qt" else 2*j+1 if slot=="phi" else j
                if "reg" in arg:
                    value=f"0 {arg['bits']} {arg['reg']} 0"
                else:
                    value=f"1 {arg['bits']} {arg['int']} 0"
                facts.append(f"getArg (argumentsAt {row['pc']}) {n}%nat=Some (arg {value})")
            facts.append(f"writes {row['pc']}=Some {row['dst']}")
        facts.extend([f"writes {loop['bound']['pc']}=Some {loop['bound']['dst']}",
                      f"edgeOf {loop['branch']['pc']}=Some ({entry},{loop['leave']})",
                      f"edgeOf {loop['back']['pc']}=Some ({loop['index']['pc']},{loop['index']['pc']})"])
        out.write("""Definition opAt loc:=match fetch image loc with Some i=>Some (opcode i)|_=>None end.
Definition writes loc:=match fetch image loc with Some i=>Some (dst i)|_=>None end.
Definition edgeOf loc:=match fetch image loc with Some i=>Some (x i,y i)|_=>None end.
Theorem provenance:
 """+" /\\\n ".join(facts)+".\nProof. vm_compute;repeat split. Qed.\n")
        out.write(f"""Definition countAtBody:=Eval vm_compute in tally image {action} {halt} {halt-entry+1}%nat {entry}.
Definition multiplicity:{{n:nat|countAtBody=Some n}}.
Proof. eexists;reflexivity. Defined.
Definition measuredCount D (e:Execution D) b:=
 match edgeOf {loop['branch']['pc']} with
 | Some (bodyStart,_)=>everyCount image {action} {halt} bodyStart (proj1_sig multiplicity)
     (initial (entryData (receiptOf (project abi e)))) (chronology (project abi e)) b
 | None=>False end.
Theorem bound D (e:Execution D) b:
 synchronized image (initial (entryData (receiptOf (project abi e))))
         (chronology (project abi e)) b ->measuredCount D e b.
Proof.
 unfold measuredCount. pose proof provenance as P.
 repeat match type of P with
 | (_ /\\ (_ /\\ _))=>destruct P as [_ P]
 end.
 rewrite (proj1 P). intro S_.
 exact (@repeated D image {action} {halt} {entry} _ {halt-entry+1}%nat
         (proj2_sig multiplicity) _ _ _ S_).
Qed.
Eval vm_compute in countAtBody.
Local Close Scope uint63_scope.
Print Assumptions provenance.
Print Assumptions bound.
End Multiplicity.
""")
