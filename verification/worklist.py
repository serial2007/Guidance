"""Lower a stack-based postorder loop reached by the compiled comparator.
Only control operations are recognized here. Tests, context propagation,
the public call mode and initial state are taken from the actual program."""
from collections import deque
import json
from production import extract, one

def checked(test):
    if not test:
        raise ValueError("Unrecognized worklist semantics")

def body(n):
    return n.get("inner",[])

def unwrap(n):
    while n["kind"] in ("ImplicitCastExpr","CXXBindTemporaryExpr","MaterializeTemporaryExpr",
                        "ExprWithCleanups","CXXFunctionalCastExpr","ParenExpr"):
        n=one(body(n))
    return n

def term(n):
    n=unwrap(n)
    children=body(n)
    k=n["kind"]
    if k=="DeclRefExpr":
        return n["referencedDecl"]["id"]
    if k=="MemberExpr":
        return (n["name"],term(one(children)))
    if k in ("CallExpr","CXXMemberCallExpr","CXXOperatorCallExpr"):
        op=unwrap(children[0])
        if op["kind"]=="MemberExpr":
            return (op["name"],term(one(body(op))),*map(term,children[1:]))
        return (op["referencedDecl"]["name"],*map(term,children[1:]))
    if k in ("UnaryOperator","BinaryOperator"):
        return (n["opcode"],*map(term,children))
    if k=="InitListExpr":
        return tuple(map(term,children))
    if k=="CXXNullPtrLiteralExpr":
        return None
    if k=="CXXBoolLiteralExpr":
        return bool(n["value"])
    raise ValueError(k)

def declaration(n):
    checked(n["kind"]=="DeclStmt")
    v=one(body(n))
    checked(v["kind"]=="VarDecl")
    return v["id"],unwrap(one(body(v)))

def compile_test(expr,roles):
    if expr in roles:
        return roles[expr]
    if isinstance(expr,bool):
        return "(literal "+str(expr).lower()+")"
    checked(isinstance(expr,tuple))
    op={"&&":"both","||":"either","!":"neg","==":"equalTo"}[expr[0]]
    return "("+op+" "+" ".join(compile_test(x,roles) for x in expr[1:])+")"

def read(n):
    doc,mode,seed=(x["id"] for x in body(n) if x["kind"]=="ParmVarDecl")
    structure,output,initial,loop,ret=body(one(x for x in body(n) if x["kind"]=="CompoundStmt"))
    frame,bit,token=(x["name"] for x in body(one(body(structure))) if x["kind"]=="FieldDecl")
    result,q=declaration(output)
    checked(q["kind"]=="CXXConstructExpr" and not body(q))
    stack,q=declaration(initial)
    checked(q["kind"]=="CXXConstructExpr")
    init=one(body(q))
    checked(init["kind"]=="CXXStdInitializerListExpr")
    checked(term(one(body(init)))==((("rootFrame",doc),seed,None),))
    checked(loop["kind"]=="WhileStmt" and ret["kind"]=="ReturnStmt")
    checked(term(one(body(unwrap(one(body(ret))))))==result)
    guard,logic=body(loop)
    checked(term(guard)==("!",("isEmpty",stack)))
    dequeue,marker,cast,queue,pruning,load,visit=body(logic)
    job,pop=declaration(dequeue)
    checked(term(pop)==("takeLast",stack))
    checked(marker["kind"]==queue["kind"]==pruning["kind"]=="IfStmt")
    test,emit=body(marker)
    append,skip=body(emit)
    checked(term(test)==(token,job) and term(append)==("append",result,(token,job)) and
            skip["kind"]=="ContinueStmt")
    key,lookup=declaration(cast)
    checked(term(lookup)==("qobject_cast",(frame,job)))
    take,push=body(queue)
    checked(term(push)==("append",stack,(None,False,key)))
    cut,stop=body(pruning)
    checked(stop["kind"]=="ContinueStmt")
    children,query=declaration(load)
    checked(term(query)==("childFrames",(frame,job)))
    checked(visit["kind"]=="ForStmt")
    start,init,cond,inc,advance=body(visit)
    it,begin=declaration(start)
    checked(not init and term(begin)==("crbegin",children) and
            term(cond)==("operator!=",it,("crend",children)) and term(inc)==("operator++",it))
    op,dest,(next_,context,tail)=term(advance)
    checked(op=="append" and dest==stack and next_==("operator*",it) and tail is None)
    roles={key:"hit",(bit,job):"inherited",mode:"setting"}
    return [compile_test(x,roles) for x in (term(take),term(cut),context)]

def bind(build,commands,tools,folder,report,fns,ir,metadata):
    source=metadata["producer"]["function"]
    paths={source:[]}
    pending=deque([source])
    matches=[]
    while pending:
        fn=pending.popleft()
        for row in ir[fn]:
            if row.get("mode")=="qt" and row["callee"]=="_ZNK10QTextFrame11childFramesEv":
                matches.append((fn,row))
            if row.get("mode")=="direct" and row["target"] not in paths:
                paths[row["target"]]=paths[fn]+[row]
                pending.append(row["target"])
    fn,query=one(matches)
    ast,_,command=extract(build,commands,fns[fn]["symbol"],tools,folder)
    predicate=read(ast)
    path=paths[fn]
    transfer=path[-1]
    slots=[i for i,item in enumerate(fns[fn]["inputs"]) if item["bits"]==1]
    mode,initial=[transfer["args"][i]["int"] for i in slots]
    if not all(x in ("0","1") for x in (mode,initial)):
        raise ValueError("The direct caller no longer supplies constant initial conditions")
    mode,initial=["true" if x=="1" else "false" for x in (mode,initial)]
    record=dict(symbol=fns[fn]["symbol"],command=command,comparand=metadata["producer"]["symbol"],
                path=[row["pc"] for row in path]+[query["pc"]],expression=predicate,
                mode=mode,seed=initial,arguments=slots)
    (report/"worklist.json").write_text(json.dumps(record,indent=1)+"\n")
    with (report/"Generated.v").open("a") as out:
        out.write(f"""Require Worklist.
Module Traversal.
Import Worklist.
Definition policy:=walk {' '.join(predicate)}.
Definition callerMode:={mode}.
Definition initialState:={initial}.
""")
        conditions="true"
        for edge in reversed(path):
            conditions=(f"(match sourceTarget {edge['pc']}%uint63 with Some n=>"
                        f"andb (I.eqb n {fns[edge['target']]['entry']}%uint63) {conditions} | None=>false end)")
        a,b=slots
        out.write(f"""Definition actualInputs :=
 if {conditions} then
 match getArg (argumentsAt {transfer['pc']}%uint63) {a}%nat,
       getArg (argumentsAt {transfer['pc']}%uint63) {b}%nat with
 | Some m,Some s=>if andb (I.eqb (kind m) 1%uint63) (I.eqb (kind s) 1%uint63)
      then Some (I.eqb (lo m) 1%uint63,I.eqb (lo s) 1%uint63) else None
 | _,_=>None end else None.
Theorem binding:actualInputs=Some (callerMode,initialState).
Proof. vm_compute;reflexivity. Qed.
""")
        out.write("""Definition projection A:=all_paths A policy callerMode.
Definition calls A xs:=projection A xs initialState.
Theorem neutral A up n xs out:
 Executes A policy callerMode (scan A up (enclose n xs)::[]) out <->
 Executes A policy callerMode (scan A up xs::[]) out.
Proof. apply transparent;cbn;[reflexivity|destruct up;reflexivity]. Qed.
Print Assumptions calls.
Print Assumptions neutral.
End Traversal.
""")
    return record
