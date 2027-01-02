"""Recover the source ABI and normal emission choices independently of lowering."""
import json
import subprocess
from pathlib import Path

def nodes(node):
    yield node
    for child in node.get("inner",[]):
        yield from nodes(child)

def extract(build,commands,symbol,tools,folder):
    full=subprocess.check_output([tools/"llvm-cxxfilt",symbol],text=True).strip()
    name=full.split("(",1)[0]
    # Definitions in headers are emitted by the application TU.
    source=[p for p,_ in commands if p.name in ("main.cpp","markdownwriter.cpp")]
    source.sort(key=lambda p:(p.name=="main.cpp")!=name.startswith("Editor::"))
    for path in source:
        cmd,=[args for p,args in commands if p==path]
        if any("GUIDANCE_VERIFY_CODEC" in t for t in cmd):
            raise ValueError("Non-production compilation command")
        if name in ("Editor::codecPublish","Editor::codecDisplay"):
            adapter=Path(__file__).resolve().parent/"entry.cpp"
            cmd=[str(adapter) if t==str(path) else t for t in cmd]
            path=adapter
        argv=[t for t in cmd if t!="-c"]+["-fsyntax-only","-Xclang","-ast-dump=json",
                "-Xclang","-ast-dump-filter="+name]
        raw=subprocess.check_output(argv,cwd=build,text=True)
        items={}
        while raw.strip():
            raw=raw.lstrip()
            item,end=json.JSONDecoder().raw_decode(raw)
            raw=raw[end:]
            if item.get("mangledName") and any(x["kind"]=="CompoundStmt" for x in item["inner"]):
                items[item["mangledName"]]=item
        if symbol in items:
            return items[symbol],items,dict(file=str(path),command=argv)
    raise ValueError(f"Actual declaration not found for {symbol}")

def spell(n):
    return n.get("name") or n.get("referencedDecl",{}).get("name","")

def one(items):
    result,=items
    return result

def relation(rows,writer):
    return one(r["target"] for r in rows[writer] if r.get("mode")=="direct" and
               "sret" in r and r["args"][r["sret"]].get("reg")==1)

def sharedEmitter(fns,rows):
    # A production result forwarder that is reached from fileVersion.
    public=one(i for i,fn in fns.items() if fn["symbol"]=="_ZN8Markdown5writeEP13QTextDocumentbb")
    return public,relation(rows,public)


def common(graph,metadata):
    # Follow the structural result from the outer call, before growing
    # the closure in the opposite direction. The two inventories must agree.
    from frontier import scan
    functions,rows=scan(graph)
    public,loop=sharedEmitter(functions,rows)
    return functions[loop]["symbol"]


def wrappers(ast,fns,ir,sequence):
    rows=[]
    for fn,code in ir.items():
        accesses=[r for r in code if r.get("target")==sequence and r.get("mode")=="direct"]
        if not accesses:
            continue
        transfer=one(accesses)
        impl=fns[fn]
        method=ast[impl["symbol"]]
        params=[dict(name=p["name"],type=p["type"]["qualType"]) for p in method["inner"]
                if p["kind"]=="ParmVarDecl"]
        if (len(params)+1!=len(impl["inputs"]) or transfer["sret"]!=0 or
                transfer["args"][0]!=impl["inputs"][0] or
                not method["type"]["qualType"].startswith("QString (")):
            raise ValueError("Unresolved result return convention")
        stop=one(r for r in code if r["op"]=="ret")
        if transfer["op"]!="call" or stop["pc"]!=transfer["pc"]+1 or stop["args"]:
            raise ValueError("Additional operation on forwarded result")
        rows.append(dict(name=method["name"],symbol=impl["symbol"],entry=impl["entry"],
                         params=params,inputs=impl["inputs"],transfer=transfer,
                         exit=stop["pc"],prefix=code[:code.index(transfer)]))
    if not rows:
        raise ValueError("No callable owner of structural result")
    return rows


def bind(build,commands,graph,metadata,tools,folder,report):
    fns={}
    ir={}
    for line in graph.open():
        r=json.loads(line)
        if "function" in r:
            fn=r["function"]
            fns[fn]=r
            ir[fn]=[]
        elif "pc" in r:
            ir[fn].append(r)
    root={r["pc"]:r for r in ir[1]}
    output=[]
    for mode,obj in (("encode","input"),("decode","decoded")):
        call=root[metadata["handoff"][mode]]
        method,items,compile_info=extract(build,commands,call["callee"],tools,folder)
        params=[r for r in method["inner"] if r["kind"]=="ParmVarDecl"]
        implicit=int(method["kind"]=="CXXMethodDecl" and method.get("storageClass")!="static")
        extra=implicit+int("sret" in call)
        if extra+len(params)!=len(call["args"]):
            raise ValueError("ABI requires additional hidden operands")
        if "sret" in call:
            doc=extra+one(i for i,a in enumerate(params) if a["type"]["qualType"]=="QTextDocument *")
            wire=call["sret"]
            if (wire!=0 or not method["type"]["qualType"].startswith("GuidanceObservation::Wire (")
                    or call["args"][doc]!=metadata["handoff"][obj]):
                raise ValueError("Unrepresented production encoder ABI")
            returned=False
        else:
            doc=0
            wire=extra+one(i for i,a in enumerate(params) if
                           a["type"]["qualType"]=="const GuidanceObservation::Wire &")
            if (call["dst"]!=metadata["handoff"][obj]["reg"] or
                    not method["type"]["qualType"].startswith("QTextDocument *(")):
                raise ValueError("Unrepresented display result ABI")
            returned=True
        if call["args"][wire]!=metadata["handoff"]["wire"]:
            raise ValueError(f"Object/transport mismatch in {method['name']}")
        output.append(dict(symbol=call["callee"],function=method["name"],command=compile_info,
                    signature=method["type"]["qualType"],params=[p["name"] for p in params],
                    doc=doc,wire=wire,returns_document=returned,pc=call["pc"],body=fns[call["target"]]["entry"]))
    writer,sequence=sharedEmitter(fns,ir)
    _,ast,_=extract(build,commands,fns[writer]["symbol"],tools,folder)
    name=fns[sequence]["symbol"]
    stmt=one(n for n in ast[name]["inner"] if n["kind"]=="CompoundStmt")
    loop=one(n for n in stmt["inner"] if n["kind"]=="ForStmt")
    decision=one(n for n in loop["inner"][-1]["inner"] if n["kind"]=="IfStmt")
    init,cond,yes,no=decision["inner"]
    var=one(init["inner"])
    if one(n for n in nodes(cond) if n["kind"]=="DeclRefExpr")["referencedDecl"]["id"]!=var["id"]:
        raise ValueError("Unbound owner test")
    test=one(spell(n) for n in nodes(var) if n["kind"]=="MemberExpr")
    code=ir[sequence]
    by_pc={r["pc"]:r for r in code}
    calls=[r for r in code if r.get("callee")]
    def method_is(r,key):
        return str(len(key))+key+"E" in r.get("callee","")
    tested=one(r for r in calls if method_is(r,test))
    check=one(r for r in code if r["op"]=="icmp" and r["args"][0].get("reg")==tested["dst"]
              and r["args"][1].get("int")=="0")
    branch=one(r for r in code if r["op"]=="br" and r["args"] and r["args"][0].get("reg")==check["dst"])
    if check["predicate"]!="ne":
        raise ValueError("Unexpected owner condition")
    choices=[]
    for arm in (yes,no):
        consumer,sub=one((r,arg) for r in arm["inner"] if r.get("kind")=="ExprWithCleanups"
            for arg in nodes(r) if arg.get("kind") in ("CallExpr","CXXMemberCallExpr")
            and arg["type"]["qualType"]=="QString")
        outer=one(n for n in nodes(consumer) if n["kind"]=="CXXMemberCallExpr"
                  and n["type"]["qualType"]=="void")
        sink=spell(outer["inner"][0])
        source=one(spell(n) for n in nodes(sub["inner"][0]) if n["kind"] in ("DeclRefExpr","MemberExpr")
                   and (n["kind"]=="MemberExpr" or n["referencedDecl"]["kind"]=="FunctionDecl"))
        prod=one(r for r in calls if method_is(r,source) and "sret" in r)
        use=one(r for r in calls if method_is(r,sink) and prod["args"][prod["sret"]] in r["args"])
        if not (prod.get("target") and use.get("target")):
            raise ValueError("Unresolved producer or consumer")
        choices.append(dict(producer=source,consumer=sink,producerPC=prod["pc"],consumerPC=use["pc"],
                            src=fns[prod["target"]]["entry"],dst=fns[use["target"]]["entry"],
                            slot=prod["sret"],argument=use["args"].index(prod["args"][prod["sret"]])))
    def path(pc):
        seen={}
        while pc not in seen:
            seen[pc]=len(seen)
            r=by_pc[pc]
            if r["op"] in ("ret","resume","unreachable","switch") or r["op"]=="br" and len(r["next"])!=1:
                break
            pc=r["next"][0] if r["next"] else pc+1
        return seen
    first,second=map(path,branch["next"])
    merge=next(pc for pc in first if pc in second)
    limit=len(code)
    data=dict(ports=output,joinPC=merge,loop=name,wrappers=wrappers(ast,fns,ir,sequence),
              targetPC=fns[sequence]["entry"],condition=test,testPC=tested["pc"],checkPC=check["pc"],
              branchPC=branch["pc"],arms=choices)
    data["freezePC"]=metadata["handoff"]["freeze"]
    data["comparePC"]=metadata["handoff"]["comparison"]
    call=root[data["comparePC"]]
    frame=fns[call["target"]]
    if (len(frame["inputs"])!=3 or [a["bits"] for a in call["args"]]!=[64]*3 or
            [a["bits"] for a in frame["inputs"]]!=[64]*3):
        raise ValueError("Unresolved comparison formals")
    data["operandFrame"]=dict(symbol=frame["symbol"],entry=frame["entry"],inputs=frame["inputs"])
    data["captureSlot"]=root[data["freezePC"]]["args"].index(metadata["handoff"]["input"])
    for role,phase in (("publisher","encode"),("display","decode")):
        endpoint=fns[root[metadata["handoff"][phase]]["target"]]
        returns=[r for r in ir[endpoint["function"]] if r["op"]=="ret"]
        if not returns or any([a["bits"] for a in r["args"]] !=
                              ([64] if phase=="decode" else []) for r in returns):
            raise ValueError("Unrepresented endpoint return operands")
        data[role]=dict(symbol=endpoint["symbol"],entry=endpoint["entry"],inputs=endpoint["inputs"],
                        exits=[r["pc"] for r in returns],returned=[r["args"] for r in returns])
    data["sequence"]=dict(symbol=name,entry=fns[sequence]["entry"],inputs=fns[sequence]["inputs"],
                           params=[dict(name=a["name"],type=a["type"]["qualType"])
                                   for a in ast[name]["inner"] if a["kind"]=="ParmVarDecl"],
                           exits=[r["pc"] for r in code if r["op"]=="ret"])
    (report/"production.json").write_text(json.dumps(data,indent=2)+"\n")
    emit(report,data,limit)
    from frontier import instrumented
    instrumented(report,metadata["handoff"],data["sequence"])
    import worklist
    worklist.bind(build,commands,tools,folder,report,fns,ir,metadata)
    import multiplicity
    multiplicity.bind(report,fns,ir,metadata)
    return data


def emit(report,data,limit):
    def transfer(r):
        return f"(transfer {r['src']} {r['dst']} {r['slot']}%nat {r['argument']}%nat)"
    enc,dec=data["ports"]
    def surface(w):
        op=w["transfer"]
        edge=f"passage {data['targetPC']} {op['args'][0]['reg']} {op['pc']} {w['exit']} 0"
        return f"(wrapper {w['entry']} {len(w['prefix'])+1}%nat ({edge}))"
    entries="::".join(surface(w) for w in data["wrappers"])+"::nil"
    freeze=data["freezePC"]
    captureSlot=data["captureSlot"]
    compare=data["comparePC"]
    with (report/"Generated.v").open("a") as f:
        f.write(fr"""Require Import Forwarding.
Local Open Scope uint63_scope.
Definition sourceTarget pos:option Id:=
 match fetch image pos with Some i=>if directCall i then Some (x i) else None|None=>None end.
Theorem abi_targets:
 sourceTarget {enc['pc']}=Some {enc['body']} /\
 sourceTarget {dec['pc']}=Some {dec['body']} /\
 returnsDocument (writer abi)=false /\ returnsDocument (reader abi)=true /\
 documentArgument (writer abi)={enc['doc']}%nat /\
 documentArgument (reader abi)={dec['doc']}%nat /\
 wireArgument (writer abi)={enc['wire']}%nat /\
 wireArgument (reader abi)={dec['wire']}%nat.
Proof. vm_compute;repeat split. Qed.
(* Recover the real input and return registers through the checked
   application ABI. No substitute register on a missing operand. *)
Definition resolvePlan :=
 match sourceTarget {enc['pc']},sourceTarget {dec['pc']},
       regAt {freeze} {captureSlot}%nat,
       regAt {enc['pc']} (documentArgument (writer abi)),
       regAt {enc['pc']} (wireArgument (writer abi)),
       regAt {dec['pc']} (wireArgument (reader abi)),
       (match fetch image {dec['pc']} with Some i=>Some (dst i)|_=>None end),
       regAt {compare} 2%nat with
 | Some src,Some dest,Some frozen,Some live,Some writeSlot,Some readSlot,Some actualRet,Some compared=>
   if andb (I.eqb src {enc['body']}) (andb (I.eqb dest {dec['body']})
      (andb (I.eqb writeSlot readSlot) (andb (I.eqb frozen live)
      (andb (I.eqb actualRet compared)
       (andb (negb (returnsDocument (writer abi))) (returnsDocument (reader abi)))))))
   then Some (schedule (prefix callPlan) (suffix callPlan) observation
               (inputPC callPlan) frozen (encodedPC callPlan) (decodedPC callPlan) actualRet)
   else None
 | _,_,_,_,_,_,_,_=>None end.
Theorem actual_binding:resolvePlan=Some callPlan.
Proof.
 unfold resolvePlan.
 destruct abi_targets as [S [T [A [B [C [D [E F]]]]]]].
 destruct handoff as [L [R [M [P [Q [_ V]]]]]].
 rewrite S,T,A,B,C,E,F,L,R,M,P,Q,V. reflexivity.
Qed.
Definition writerRoute:=fork {data['testPC']} {data['checkPC']} {data['branchPC']} {data['joinPC']}
 {transfer(data['arms'][0])} {transfer(data['arms'][1])}.
Theorem source_dispatch:forall visits,
 map (route image writerRoute {limit}%nat) visits=map (expected writerRoute) visits.
Proof. apply ordered_emission;vm_compute;reflexivity. Qed.
Fixpoint choices {{D:Type}} (trace:list (Step D)) :=
 match trace with
 | []=>[]
 | step::rest=>let tail:=choices rest in
   if Nat.eqb (location step) (small (splitPC writerRoute)) then
      match control step with Some (_,v)=>nonzero v::tail|None=>tail end
   else tail end.
Definition replayDispatch (D:Type) (e:Execution D):=
 map (route image writerRoute {limit}%nat) (choices (chronology (project abi e))).
Definition writerEntries:list Wrapper:={entries}.
Theorem writerFamily:family image writerEntries.
Proof.
 unfold family,writerEntries. intros w. cbn [member].
 repeat (intros [->|H];[unfold accepts;vm_compute;repeat split|revert H]).
 intro F;contradiction.
Qed.
Local Close Scope uint63_scope.
Definition writer_coverage D dec :=
 coverageWithCalls image writerEntries writerFamily callPlan abi D dec ids (fixed D dec).
Print Assumptions writer_coverage.
Print Assumptions source_dispatch.
Print Assumptions abi_targets.
""")
