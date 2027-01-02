"""Discover Qt ownership from the kit used by the application, without linking Qt IR."""
from pathlib import Path
import hashlib
import subprocess
import re


def inventory(build,tools,folder):
    root=Path(subprocess.check_output(["pkg-config","--variable=includedir","Qt6Core"],text=True).strip()).resolve()
    commands=subprocess.check_output(["ninja","-t","commands","Guidance"],cwd=build,text=True)
    if str(root) not in commands:
        raise RuntimeError("Qt headers differ from the production kit")
    libs=sorted({Path(x).resolve() for x in re.findall(r"/[^\s;]+/libQt6\w+\.so(?:\.\d+)*",commands)
                 if Path(x).is_file()})
    if not libs:
        raise RuntimeError("Cannot establish linked Qt modules")
    names={}
    metadata={}
    for library in libs:
        symbols=subprocess.check_output([tools/"llvm-nm","-D","--defined-only","--format=posix",
                                         library],text=True)
        for row in symbols.splitlines():
            name,kind,*_=row.split()
            if kind in ("T","W","i"):
                names[name.split("@")[0]]=library.name
        metadata[str(library)]=hashlib.sha256(library.read_bytes()).hexdigest()
    out=folder/"qt-symbols.tsv"
    out.write_text("".join(f"{name}\t{origin}\n" for name,origin in sorted(names.items())))
    return dict(headers=str(root),libraries=metadata,symbols=len(names))


def validate(reader,bitcode,graph,report):
    """Compare the independent relocation-based ABI projection with the image."""
    import json
    names=report.parent/"names"
    snapshot={}
    with names.open("w") as out,graph.open() as rows:
        for line in rows:
            r=json.loads(line)
            if "function" in r:
                print("f",r["entry"],r["symbol"],file=out)
            if "global" in r:
                print("g",r["global"],r["symbol"],file=out)
        for key,api in json.loads((report/"qt-contracts.json").read_text()).items():
            print("q",key,api["name"],file=out)
            for pc in api["calls"]:
                snapshot[pc]=api["name"]
    with names.open() as source,(report/"qt-abi.txt").open("w") as out:
        subprocess.run([reader,bitcode],stdin=source,stdout=out,check=True)
    stream=bytearray()
    chunks=[]
    with (report/"qt-abi.txt").open() as rows:
        for i,line in enumerate(rows):
            pc,*fields=map(int,line.split())
            if i%512==0:
                chunks.append(len(stream))
            if pc not in snapshot:
                raise ValueError(f"Unexpected or duplicate Qt projection at {pc}")
            del snapshot[pc]
            for word in (pc,len(fields),*fields):
                if not 0<=word<1<<32:
                    raise ValueError("Qt ABI field overflow")
                stream.extend(40+((word>>(5*k))&31) for k in range(7))
    if snapshot or not chunks:
        raise ValueError("Missing Qt calls in independent projection")
    count=i+1
    chunks.append(len(stream))
    with (report/"NativeCodec.v").open("a") as dest:
        dest.write('Definition reference:PrimString.string:="'+stream.decode('ascii')+'"%pstring.\n')
        dest.write('''Definition word pos:=offset reference pos 7%nat.
Fixpoint flatten (a:list Arg):list Id:=match a with nil=>nil
 | h::r=>kind h::bits h::lo h::hi h::flatten r end.
Fixpoint identical pos (xs:list Id) n:=match xs with
 | nil=>I.eqb n 0
 | h::r=>if I.eqb h (word pos) then identical (I.add pos 7) r (I.sub n 1) else false end.
Fixpoint abiCheck (k:nat) (base stop:Id):bool:=match k with
 | O=>I.eqb base stop
 | S n=>match fetch image (word base) with
   | None=>false
   | Some op=>match opcode op with
     | Op_qt=>let size:=word (I.add base 7) in
       let start:=I.add base 14 in
       let data:=block op::dst op::width op::x op::y op::z op::flatten (args op) in
       if identical start data size then abiCheck n (I.add start (I.mul 7 size)) stop
       else false
     | _=>false end end end.
''')
        for i,(start,stop) in enumerate(zip(chunks,chunks[1:])):
            dest.write(f"Theorem qt_abi_{i}:abiCheck {min(512,count-i*512)}%nat {start} {stop}=true.\n")
            dest.write("Proof. vm_compute. reflexivity. Qed.\n")
    return count
