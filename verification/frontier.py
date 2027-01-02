"""Backward substitution from the real returning SSA value. No format list,
old proof premise, predetermined branch PC or example is an input."""
import re
import json


def scan(graph):
    functions={}
    instructions={}
    with graph.open() as stream:
        for line in stream:
            r=json.loads(line)
            if "function" in r:
                owner=r["function"]
                functions[owner]=r
            elif "op" in r:
                instructions.setdefault(owner,[]).append(r)
    return functions,instructions


def provenance(r):
    return {k:r[k] for k in ("pc","op","location","dst","callee","target","next","args") if k in r}


def decision_sites(origins):
    entries=[]
    for branch in origins:
        if "constant" in branch:
            continue
        head=branch["operands"][0]
        source,line,column=head["location"].rsplit(":",2)
        if source!="src/editor/editor.h" or int(line)<=0 or int(column)<=0:
            raise ValueError("No compiler origin for the source comparison operand")
        entries.append(f"({branch['site']['pc']},{line},{column})")
    return "Definition decisionSites:list (Id*Id*Id):=\n "+"::\n ".join(entries)+"::nil.\n"


def make(graph,report):
    functions,code=scan(graph)
    main=code[1]
    ret,=[r for r in main if r["op"]=="ret"]
    origin,=[r for r in main if r["dst"]==ret["args"][0]["reg"]]
    if origin.get("mode")!="direct" or origin["bits"]!=1:
        raise ValueError("Unresolved return producer; cannot issue a coverage certificate")
    body=code[origin['target']]
    blocks={}
    for row in body:
        blocks.setdefault(row["block"],[]).append(row)
    origins=[]
    defs={r["dst"]:r for r in body}
    # Follow real reaching definitions of each branch test, stopping at
    # actual arguments/loads/calls. Keep the edges as proof provenance.
    def cone(value,seen):
        if "reg" not in value or value["reg"] not in defs or value["reg"] in seen:
            return []
        seen.add(value["reg"])
        r=defs[value["reg"]]
        children=[] if r["op"] in ("call","invoke","load") else r["args"]
        return [r]+[i for a in children for i in cone(a,seen)]

    def build(b,prev,active,path):
        if b in active:
            raise ValueError("Cyclic decision slice requires a fixed point")
        active=active|{b}
        block=blocks[b]
        end=block[-1]
        if end["op"]=="br":
            if len(end["next"])==1:
                return build(end["next"][0],b,active,path)
            origins.append(dict(site=provenance(end),path=path,
                                operands=[provenance(x) for x in cone(end["args"][0],set())]))
            arms=[build(n,b,active,path+[[end['pc'],j==0]]) for j,n in enumerate(end["next"])]
            return f"(branch {end['pc']} {arms[0]} {arms[1]})"
        if end["op"]=="invoke":
            # Only a normal edge supplies an SSA return. An exception or
            # omitted branch has no value; it cannot satisfy definedness.
            return build(end["next"][0],b,active,path)
        if end["op"]!="ret":
            raise ValueError(f"Unrepresented normal exit at {end['pc']}")
        arg=end["args"][0]
        proof=[end]
        while "reg" in arg and arg["reg"] in defs:
            row=defs[arg["reg"]]
            if row["block"]!=b or row["op"]!="phi":
                break
            if row in proof:
                raise ValueError("Recursive PHI")
            proof.append(row)
            arg=row["args"][row["incoming"].index(prev)]
        if "int" in arg:
            origins.append(dict(site=provenance(blocks[prev][-1]),path=path,constant=arg,
                                operands=[provenance(x) for x in proof]))
            return "(valueOf "+("true" if int(arg["int"]) else "false")+")"
        origins.append(dict(site=provenance(end),path=path,
                       operands=[provenance(x) for x in cone(arg,set())+proof[1:]]))
        return f"(readAtPC {end['pc']})"

    by_reg={r["dst"]:r for r in main}
    a,b=origin["args"][-2:]
    left=by_reg[a["reg"]]
    right=by_reg[b["reg"]]
    expr=build(body[0]['block'],None,set(),[])
    # Derive the cut sequence from normal continuations. The first PC is
    # implicit. A cut is the entry to the next call; its preimage includes
    # all nested effects of the previous call and the intervening SSA.
    mainpc={r["pc"]:r for r in main}
    chain=[]
    cursor=main[0]
    visited=set()
    while cursor["pc"] not in visited:
        visited.add(cursor["pc"])
        op=cursor["op"]
        if op=="ret":
            chain.append(cursor)
            break
        if op in ("call","invoke") and cursor["mode"]!="intrinsic":
            chain.append(cursor)
        if op=="br" and len(cursor["next"])!=1 or op in ("switch","resume","unreachable"):
            raise ValueError("Root has no single mandatory call spine")
        cursor=mainpc[cursor["next"][0] if cursor["next"] else cursor["pc"]+1]
    if not chain or chain[-1]!=ret:
        raise ValueError("Unaccounted exit in call sequence")
    pivot=chain.index(origin)
    # Recover the wire from a structural-return producer and its unique
    # consumer writing the right-hand operand. No format names are needed.
    flows=[]
    for i,producer in enumerate(chain[:pivot]):
        if producer.get("mode")!="direct" or "sret" not in producer:
            continue
        wire=producer["args"][producer["sret"]]
        if "reg" not in wire:
            continue
        for reader in chain[i+1:pivot]:
            if reader.get("mode")=="direct" and wire in reader["args"] and reader["dst"]==b.get("reg"):
                flows.append((producer,reader,wire))
    producer,reader,wire=flows[0] if len(flows)==1 else (None,None,None)
    if not producer:
        raise ValueError("Cannot derive a unique ABI handoff from the two operands")
    # The input object must be shared by the snapshot path and encoder.
    uses=[(op,v) for op in chain[:chain.index(producer)] for v in op["args"]
          if "reg" in v and v in producer["args"] and v!=wire]
    capture,live=uses[0] if len(uses)==1 else (None,None)
    if not capture:
        raise ValueError("Unresolved input snapshot origin")
    def normal(r):
        return r["next"][0] if r["op"]=="invoke" else r["pc"]+1
    transfer={"input":live,"wire":wire,"decoded":b,"freeze":capture["pc"],
              "encode":producer["pc"],"decode":reader["pc"],"comparison":origin["pc"]}

    def pcs(seq):
        return "::".join(str(r["pc"]) for r in seq)+"::nil"
    def port(call,doc,wire):
        func=functions[call["target"]]
        ret=[r["pc"] for r in code[call["target"]] if r["op"]=="ret"]
        if not ret:
            raise ValueError("No return at a measured ABI boundary")
        result=doc.get("reg")==call["dst"]
        n=0 if result else call["args"].index(doc)
        return f"(port {func['entry']} ({'::'.join(map(str,ret))}::nil) {n} {call['args'].index(wire)} {str(result).lower()})"
    # Trace the left-hand value to its actual SSA producer, back
    # through the receiver's structure-return allocation. Do not
    # identify a snapshot by callee spelling, position or a fixed PC.
    if (left.get("mode")!="library" or len(left["args"])!=1 or
            capture.get("mode")!="direct" or "sret" not in capture or
            capture["args"][capture["sret"]]!=left["args"][0] or
            left["args"][0].get("bits")!=64 or left["bits"]!=64):
        raise ValueError("Cannot derive snapshot storage from comparison operand")
    hold=left["args"][0]["reg"]
    alloc=by_reg[hold]
    if alloc["op"]!="alloca":
        raise ValueError("Snapshot cell is not local to this invocation")
    cut_at,lookup_at,writer_at=map(chain.index,(capture,left,producer))
    if not cut_at<lookup_at or writer_at!=lookup_at+1:
        raise ValueError("Unexpected operation between snapshot access and publication")
    audit=dict(storage=hold,allocation=alloc["pc"],accessor=provenance(left),
               output=a["reg"],entry_extent=len(main),capture_argument=capture["sret"],
               live_argument=capture["args"].index(live))
    dest=report/"Generated.v"
    dest.write_text(fr"""Require Import NativeCodec Decision.
Require Import Control.
Definition controlPossible:=Progress.initialProgress image (small (count image)).
Inductive ControlStatus:=ControlImpossible | ControlUnknown.
Eval vm_compute in (if controlPossible then ControlUnknown else ControlImpossible).
Local Open Scope uint63_scope.
Definition observation:Expression:={expr}.
{decision_sites(origins)}
Definition callPlan:=schedule ({pcs(chain[:pivot+1])}) ({pcs(chain[pivot+1:])}) observation
 {capture['pc']} {live['reg']} {normal(producer)} {normal(reader)} {b['reg']}.
Local Close Scope uint63_scope.
Definition abi:=ports {port(producer,live,wire)} {port(reader,b,wire)}.
Local Open Scope uint63_scope.
Definition callerExtent:={len(main)}%nat.
Definition storagePC:Id:={alloc['pc']}.
Definition accessPC:Id:={left['pc']}.
Definition afterAccess:Id:={normal(left)}.
Definition publicationPC:Id:={producer['pc']}.
Definition storageSlot:Id:={hold}.
Definition compareLeft:Id:={a['reg']}.
Definition receiverArg:={capture["sret"]}%nat.
Definition originalArg:={capture["args"].index(live)}%nat.
Definition toAccess:list Id:={pcs(chain[cut_at+1:lookup_at+1])}.
Definition fromPublication:list Id:={pcs(chain[writer_at+1:pivot+1])}.
Local Close Scope uint63_scope.
Section Symbolic.
Variable D:Type.
Variable dec:forall a b:D,{{a=b}}+{{a<>b}}.
Variable original:D.
Variable actual:Run D.
Definition baseIds : list nat := Eval lazy in
 (keys (proofPlan image callPlan D dec original actual)).
Variable side:list Access.
Definition coordinates:list nat:=Eval lazy in
 (keys (chainProof image callPlan D dec original actual side)).
Variable physical:InvocationPair D.
Definition ids:list nat:=Eval lazy in
 (keys (sourceProof image callPlan abi D dec original physical)).
Set Printing Depth 10000.
Set Printing Width 50000000.
Eval lazy beta iota zeta delta
 [frontier keys sourceProof requireEvidence gateList windowsFor windows obligationsAt portsMatch extend
  chainProof preimage transportLeft proofPlan chain combine pending guard under map app fst snd
  normalize solved branching relay reflectCheck reduceEquality arity Nat.add
  Datatypes.length observation callPlan cone prefix suffix trace inspected frozen reopened]
 in (frontier (sourceProof image callPlan abi D dec original physical)).
End Symbolic.
(* Reducing with section variables ensures input independence.
   Check the actual wire and endpoint register uses on the loaded image. *)
Definition argumentsAt pos := match fetch image pos with
 | Some op=>args op | None=>nil end.
Fixpoint getArg (xs:list Arg) n:=match xs,n with
 | nil,_=>None|a::_,O=>Some a|_::xs,S k=>getArg xs k end.
Definition dataIndex pos n:=match fetch image pos with
 | Some i=>match opcode i with Op_qt | Op_library=>S (S (Nat.double n))|_=>n end
 | _=>n end.
Definition regAt pos n:=match getArg (argumentsAt pos) (dataIndex pos n) with
 | Some a=>if I.eqb (kind a) 0%uint63 then Some (lo a) else None
 | None=>None end.
Theorem handoff:
 regAt {producer['pc']}%uint63 {producer['sret']}=Some {wire['reg']}%uint63 /\
 regAt {reader['pc']}%uint63 {reader['args'].index(wire)}=Some {wire['reg']}%uint63 /\
 regAt {capture['pc']}%uint63 {capture['args'].index(live)}=Some (inputReg callPlan) /\
 regAt {producer['pc']}%uint63 {producer['args'].index(live)}=Some (inputReg callPlan) /\
 (match fetch image {reader['pc']}%uint63 with Some i=>Some (dst i)|_=>None end)=Some (decodedReg callPlan) /\
 returnsDocument (reader abi)=true /\
 regAt {origin['pc']}%uint63 {origin['args'].index(b)}=Some (decodedReg callPlan).
Proof. vm_compute. repeat split. Qed.
Section Concrete.
Variable D:Type.
Variable dec:forall a b:D,{{a=b}}+{{a<>b}}.
Theorem baseFixed:frozenKeys image callPlan D dec baseIds.
Proof. intros original a. reflexivity. Qed.
Theorem coordinatesFixed:stableNative image callPlan D dec coordinates.
Proof. intros original a es. reflexivity. Qed.
Theorem fixed:fixedSource image callPlan abi D dec ids.
Proof. intros original a. reflexivity. Qed.
Definition Encode:=encode image callPlan D dec.
Definition Decode:=decode image callPlan D.
Definition sourceEntry:=nativeInput (D:=D) abi.
Definition sourceExit:=nativeOutput (D:=D) abi.
Definition formulas:=sourceProof image callPlan abi D dec.
Definition G k :=caseAt image callPlan abi D dec k.
Definition physicalEntry:=initialObject (D:=D) abi.
Definition physicalExit:=finalObject (D:=D) abi.
Theorem closes (X:Type) (C:X->D) x (e:Execution D):
 (forall k,member k ids->G k (C x) e)->
 physicalEntry e=Some (C x) /\ physicalExit e=Some (C x) /\
 Decode (Encode (C x) (receiptOf (project abi e)))=Some (C x) /\
 evaluates image (initial (entryData (receiptOf (project abi e)))) true.
Proof.
 intro H. destruct (projection_closes image callPlan abi D dec ids fixed (C x) e H)
    as [Z [B _]]. split.
 - destruct (option_dec dec (physicalEntry e) (Some (C x))) as [E|N];[exact E|].
   destruct (coverBoth _ _ _ _ _ _ fixed (C x) e (fun Q=>N (proj1 Q))) as [k [M F]].
   contradiction (F (H k M)).
 - split;[exact Z|].
   pose proof (model_sufficient image callPlan D dec coordinates coordinatesFixed (C x)
      (receiptOf (project abi e)) (nativeBinding callPlan (project abi e)) (fun k _ P M=>B _ _ M)) as K.
   split.
   + apply (all_sufficient image callPlan D dec baseIds baseFixed).
     intros k _ P M. exact (K k P M).
   + apply (realized image callPlan D dec baseIds baseFixed (C x) (receiptOf (project abi e))).
     intros k _ P M. exact (K k P M).
Qed.
Definition locate_difference (X:Type) (C:X->D) x (e:Execution D)
 (failure:physicalExit e<>Some (C x)):
 {{k:nat|member k ids /\ ~G k (C x) e}}:=
 locate image callPlan abi D dec ids fixed (C x) e failure.
Definition cover_all:=coverBoth image callPlan abi D dec ids fixed.
Definition comparison_scope:=bound_decision image callPlan abi D dec ids fixed.
End Concrete.
Print Assumptions handoff.
Print Assumptions fixed.
Print Assumptions closes.
Print Assumptions locate_difference.
Print Assumptions faithful.
Print Assumptions cover_all.
Print Assumptions comparison_scope.
""")
    import routing
    routing.emit(report,functions,code,origin["pc"])
    return dict(entry=functions[1],producer=functions[origin["target"]],expression=expr,
                handoff=transfer,snapshot_flow=audit,cuts=[provenance(r) for r in chain],substitutions=origins)


def instrumented(report,handoff,seq):
    ret="::".join(str(x) for x in seq["exits"])+"::nil"
    with (report/"Generated.v").open("a") as f:
        f.write(fr"""Require Import PacketVerdict.
Definition measuredSites:=sites {handoff['encode']} {handoff['decode']} image callPlan {handoff['comparison']} writerEntries ({ret}).
Definition inspectWriters p:=audited p measuredSites.
Definition firstBrokenWriter p:=firstInvalid p measuredSites (calls p).
Definition writer_evidence p:=audited_results p measuredSites.
Definition packetCondition:=condition abi measuredSites.
Definition checkObserved:=verdict abi measuredSites.
Definition checkObserved_exact:=acceptedPacket abi measuredSites.
Definition diagnoseObserved:=
 decidePacket abi measuredSites ids (fixed ByteString wire_dec).
Definition changed_operands:=
 operand_failure abi measuredSites ids (fixed ByteString wire_dec).
Definition packetViolation:=
 violation image callPlan abi measuredSites ids (fixed ByteString wire_dec).
Definition capture_difference:=
 difference image callPlan abi measuredSites ids (fixed ByteString wire_dec).
Definition capture_missing:=
 missing image callPlan abi measuredSites ids (fixed ByteString wire_dec).
Definition capture_registered:=
 registered image callPlan abi measuredSites ids (fixed ByteString wire_dec).
Definition capture_independent:=independent abi measuredSites.
Theorem capture_closes d p e:
 (forall k,member k ids->G ByteString wire_dec k d (attach abi measuredSites e p))->
 physicalEntry ByteString e=Some d /\ physicalExit ByteString e=Some d /\
 exists w r, pair p abi measuredSites=Some (w,r) /\
  partsAgree abi measuredSites e w r p=true /\ unpack (Some (exit_ r))=Some d.
Proof.
 intro H.
 destruct (closes ByteString wire_dec ByteString (fun x=>x) d _ H) as [A [B _]].
 destruct (capture_independent e p) as [L [R _]].
 unfold physicalEntry,physicalExit in *.
 rewrite L in A. rewrite R in B. split;[exact A|].
 split;[exact B|exact (capture_registered _ _ _ H)].
Qed.
Print Assumptions capture_closes.
Print Assumptions packetViolation.
Print Assumptions diagnoseObserved.
Definition invalid_writer p (bad:inspectWriters p=false) :
 forall d e,{{k:nat|member k ids /\ ~G ByteString wire_dec k d (attach abi measuredSites e p)}}.
Proof.
 intros d e. apply capture_missing. unfold selectMonitor.
 now rewrite (failed_audit p abi measuredSites bad).
Defined.
Theorem accepted_writer p:checkObserved p=Some true->inspectWriters p=true.
Proof.
 unfold checkObserved,verdict. destruct (pair _ _ _) as [[w r]|] eqn:E;[|discriminate].
 intro. exact (pair_audit _ _ _ _ _ E).
Qed.
Theorem measured_operands d p e:
 (forall k,member k ids->G ByteString wire_dec k d (attach abi measuredSites e p))->
 sameOperands p d=true.
Proof.
 intro K. destruct (sameOperands p d) eqn:A;[reflexivity|].
 destruct (changed_operands p d e A) as [k [M N]]. contradiction (N (K k M)).
Qed.
Print Assumptions measured_operands.
Print Assumptions writer_evidence.
Print Assumptions invalid_writer.
Print Assumptions accepted_writer.
""")


def export(report,metadata):
    """The kernel's symbolic reduction is the only source of members."""
    log="\n"+(report/"compile.log").read_text()
    end=log.index(": list Formula")
    start=log.rindex("\n     = (",0,end)
    term=log[start:end].strip().removeprefix("=").strip()
    chunks=re.split(r"\) :: (?=\(\d+, )",term)
    members=[]
    for n,chunk in enumerate(chunks):
        if n+1==len(chunks):
            if not chunk.endswith(") :: [ ]"):
                raise ValueError("Truncated symbolic reduction")
            chunk=chunk.removesuffix(") :: [ ]")
        ident,raw=chunk.removeprefix("(").split(", ",1)
        # Optional origin labels, never used to create or discharge a VC.
        refs=list(dict.fromkeys(map(int,re.findall(
            r"(?:decision image|segment image|nextCursor image|readAtPC|branch) (\d+)",raw))))
        members.append(dict(index=int(ident),formula=raw,pcs=refs))
    if not members or len({m["index"] for m in members})!=len(members):
        raise ValueError("Empty or aliased frontier")
    # The unproved and certified ID streams are projections of the
    # kernel-checked partition. Neither roles nor priorities select IDs.
    (report/"G-original.json").write_text(json.dumps(dict(**metadata,members=members),
                                                    ensure_ascii=False,indent=1)+"\n")
    pair,=re.findall(r"^\s*= \(([\d :\[\]\s]+),\s*([\d :\[\]\s]+)\)\s*: list nat \* list nat",log,re.M)
    def parse(term):
        if not re.fullmatch(r"\s*(?:\d+\s*::\s*)*\[\s*\]\s*",term):
            raise ValueError("Incomplete symbolic partition")
        return [int(n) for n in re.findall(r"\d+",term)]
    done,kept=map(parse,pair)
    initial={row["index"]:row for row in members}
    if sorted(done+kept)!=sorted(initial):
        raise ValueError("Repeated, missing or invented obligation")
    if done!=[k for k in initial if k in done] or kept!=[k for k in initial if k in kept]:
        raise ValueError("Certificate changed derivation order")
    result=dict(**metadata,members=[initial[k] for k in kept],established=[initial[k] for k in done])
    (report/"G.json").write_text(json.dumps(result,ensure_ascii=False,indent=1)+"\n")
    return len(kept),len(done)
