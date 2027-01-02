#!/usr/bin/env python3
"""Propose a proof file for a real guidance_capture_packet byte stream.

The producer does not persist data. Use a private directory. Only numeric
values and a restricted A..P alphabet derived from the packet enter terms.
Never turn the observed return value into a proof assumption.
"""
import argparse
import hashlib
import json
from pathlib import Path
import resource
import shutil
import struct
import subprocess

U64=struct.Struct("<Q")
MAX32=(1<<32)-1


def integer(n):
    return f"(word64 {n & MAX32}%uint63 {n>>32}%uint63)"


def natural(n):
    if n>MAX32:
        raise ValueError("outside this image's supported address range")
    return f"(small {n}%uint63)"


def blob(data):
    if len(data)>MAX32//2:
        raise ValueError("payload exceeds PrimString projection")
    spelling=data.hex().translate(str.maketrans("0123456789abcdef","ABCDEFGHIJKLMNOP"))
    return f'(blob "{spelling}"%pstring)'


def sequence(items):
    # Balanced concatenation bounds the frontend and kernel term depth.
    layer=["("+"::".join(items[i:i+128])+"::nil)" for i in range(0,len(items),128)]
    while len(layer)>1:
        layer=[f"({layer[i]}++{layer[i+1]})" if i+1<len(layer) else layer[i]
               for i in range(0,len(layer),2)]
    return layer[0] if layer else "nil"


class Proposal:
    def __init__(self,data):
        self.data=data
        self.pos=0

    def word(self):
        if self.pos+8>len(self.data):
            raise ValueError("truncated native word")
        n,=U64.unpack_from(self.data,self.pos)
        self.pos+=8
        return n

    def flag(self):
        n=self.word()
        if n>1:
            raise ValueError("invalid flag")
        return "true" if n else "false"

    def field(self):
        start=natural(self.word())
        pc=natural(self.word())
        ptr=integer(self.word())
        valid=self.flag()
        n=self.word()
        if n>len(self.data)-self.pos:
            raise ValueError("field extends beyond packet")
        value=blob(self.data[self.pos:self.pos+n])
        self.pos+=n
        return f"(field ByteString {start} {pc} {ptr} {valid} {value})"

    def read(self):
        lost=self.flag()
        frames=[]
        count=self.word()
        if count>(len(self.data)-self.pos)//112:
            raise ValueError("truncated activation list")
        for _ in range(count):
            fn,first,past=(natural(self.word()) for _ in range(3))
            ok=self.flag()
            frames.append(f"(Capture.call {fn} {first} {past} {ok} {self.field()} {self.field()})")
        count=self.word()
        if count>(len(self.data)-self.pos)//80:
            raise ValueError("truncated comparison channels")
        comparisons=[f"({self.field()},{self.field()})" for _ in range(count)]
        count=self.word()
        if count*40>len(self.data)-self.pos:
            raise ValueError("truncated document observations")
        snapshots=sequence([self.field() for _ in range(count)])
        samples=[]
        count=self.word()
        if count*32>len(self.data)-self.pos:
            raise ValueError("non-exact instruction extent")
        for _ in range(count):
            site=natural(self.word())
            width=self.word()
            word=self.word()
            if width>64 or word.bit_length()>width:
                raise ValueError("non-canonical control operand")
            size=self.word()
            if size>(len(self.data)-self.pos)//8:
                raise ValueError("truncated ABI argument vector")
            values=sequence([integer(self.word()) for _ in range(size)])
            samples.append(f"(Capture.sample {site} {width} {integer(word)} {values})")
        if self.pos!=len(self.data):
            raise ValueError("trailing bytes in capture")
        return f"packet {lost} {sequence(frames)} {sequence(comparisons)} {snapshots} {sequence(samples)}"


def evidence(raw,image):
    if raw[:68]!=b"GDCA"+image.encode("ascii"):
        raise ValueError("wrong trace version or linked module")
    data=raw[68:]
    term=Proposal(data).read()
    return f"""Require Import PacketVerdict Generated Measured Signals.
Definition input:Recording:=recordingOf {blob(data)} ({term}).
Definition recorded:=received input.
(* Only offsets and labels leave the private channel. The assertions
   are for every completion of the recorded run, even an incomplete one. *)
Definition review:=match pair recorded abi measuredSites with
 | Some (w,_)=>signals recorded (bytes (entry_ w)) | None=>nil end.
Set Printing Width 10000.
Eval vm_compute in review.
Eval vm_compute in intact input.
Eval vm_compute in
 match receipts writerEntries (calls recorded) with
 | nil=>None | _=>Some (andb (negb (lost recorded)) (inspectWriters recorded))
 end.
Eval vm_compute in checkObserved recorded.
"""


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet",type=Path)
    parser.add_argument("out",type=Path)
    parser.add_argument("--report",type=Path,
                        default=Path(__file__).resolve().parents[1]/"build/verification/report")
    opt=parser.parse_args()
    report=opt.report.resolve()
    manifest=json.loads((report/"manifest.json").read_text())
    if report.parent.joinpath("verification.json").exists():
        current=json.loads((report.parent/"verification.json").read_text())
        if current.get("status")!="derived":
            raise ValueError("incomplete capture build")
    for file,digest in manifest["outputs"].items():
        if hashlib.sha256((report/file).read_bytes()).hexdigest()!=digest:
            raise ValueError(f"changed proof input: {file}")
    out=opt.out.resolve()
    if report==out or report in out.parents:
        parser.error("use a separate private directory")
    text=evidence(opt.packet.read_bytes(),manifest["linked_ir"])
    out.mkdir(mode=0o700,parents=True,exist_ok=False)
    soft,hard=resource.getrlimit(resource.RLIMIT_STACK)
    if soft!=resource.RLIM_INFINITY:
        size=max(soft,128*1024*1024)
        resource.setrlimit(resource.RLIMIT_STACK,
                          (size if hard==resource.RLIM_INFINITY else min(size,hard),hard))
    with (out/"compile.log").open("w") as log:
        for file in manifest["proof_order"]:
            shutil.copyfile(report/file,out/file)
            subprocess.run(["rocq","compile","-q",file],cwd=out,stdout=log,
                           stderr=subprocess.STDOUT,check=True)
        (out/"Recorded.v").write_text(text)
        subprocess.run(["rocq","compile","-q","Recorded.v"],cwd=out,stdout=log,
                       stderr=subprocess.STDOUT,check=True)
    with (out/"kernel.log").open("w") as log:
        subprocess.run(["rocq","check","-silent","-o","Recorded"],cwd=out,stdout=log,
                       stderr=subprocess.STDOUT,check=True)
    def summary(file):
        return sorted(x.strip() for x in file.read_text().splitlines() if x.strip())
    if summary(out/"kernel.log")!=summary(report/"corelib.log"):
        raise ValueError("additional trusted assumptions")
    verdict=(out/"compile.log").read_text().rsplit(": option bool",2)
    if len(verdict)!=3:
        raise RuntimeError("No recorded verdict from Rocq")
    payload,sep,report_=verdict[0].rpartition(": bool")
    if not sep or payload.rsplit("=",1)[-1].strip()!="true":
        raise ValueError("Proposed capture did not re-encode to the original payload")
    surface=report_.rsplit("=",1)[1].strip()
    status=verdict[1].rsplit("=",1)[1].strip()
    observed={"Some true":"writer operands, return addresses and bytes agree",
              "Some false":"writer observations incomplete or inconsistent",
              "None":"no measured writer invocation"}
    labels={"Some true":"observed bytes agree","Some false":"observed document, comparison operands or wire differ",
            "None":"missing, ambiguous or incomplete capture"}
    if status not in labels or surface not in observed:
        raise RuntimeError("Unexpected verdict")
    window=payload.rsplit(": list (nat * Reading)",1)
    if len(window)!=2:
        raise RuntimeError("Missing kernel observation scope")
    print("Measured obligations and first differing offsets:", window[0].rsplit("=",1)[-1].strip())
    print("Kernel checked the payload.",observed[surface]+".",labels[status]+".",
          "The verdict alone does not establish application correctness or reachability.")


if __name__=="__main__":
    main()
