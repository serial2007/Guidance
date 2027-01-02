"""Identify library calls from the production link and compiler definition origins."""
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
    # Intersect loader-resolved paths with direct ELF dependencies.
    # A symbol spelling, include name, or a dependency's dependency
    # is not sufficient evidence of a foreign definition.
    binary=build/"Guidance"
    dynamic=subprocess.check_output([tools/"llvm-readelf","-d",binary],text=True)
    needed=set(re.findall(r"\(NEEDED\).*?\[([^\]]+)\]",dynamic))
    resolved=subprocess.check_output(["ldd",binary],text=True)
    loaded={Path(path).resolve() for name,path in re.findall(r"^\s*(\S+)\s+=>\s+(/\S+)",resolved,re.M)
            if name in needed}
    if not loaded:
        raise RuntimeError("Missing linked library inventory")
    qt=set(libs)
    names={}
    metadata={}
    for library in sorted(qt|loaded):
        symbols=subprocess.check_output([tools/"llvm-nm","-D","--defined-only","--format=posix",
                                         library],text=True)
        for row in symbols.splitlines():
            name,kind,*_=row.split()
            if kind in ("T","W","i") and ("@" not in name or "@@" in name):
                names.setdefault(name.split("@")[0],set()).add(library)
        metadata[str(library)]=hashlib.sha256(library.read_bytes()).hexdigest()
    # Only unambiguous exported functions cross the binary boundary.
    bound={key:next(iter(owners)) for key,owners in names.items() if len(owners)==1}
    search=subprocess.run([tools/"clang++","-x","c++","-E","-v","-"],text=True,input="",
                          stdout=subprocess.DEVNULL,stderr=subprocess.PIPE,check=True).stderr
    roots=sorted({Path(x.strip()).resolve() for x in search.splitlines()
                  if x.strip().startswith("/") and "/c++/" in x and Path(x.strip()).is_dir()})
    out=folder/"qt-symbols.tsv"
    with out.open("w") as f:
        for directory in roots:
            print("header",directory,"-",sep="\t",file=f)
        for name,origin in sorted(bound.items()):
            print("qt" if origin in qt else "library",name,origin,sep="\t",file=f)
    return dict(headers=str(root),cpp_headers=list(map(str,roots)),libraries=metadata,
                symbols=len(bound),ambiguous=len(names)-len(bound))


def validate(reader,bitcode,graph,report):
    """Compare the independent relocation-based ABI projection with the image."""
    import json
    names=report.parent/"names"
    snapshot=set()
    libraries=set()
    fixed=set()
    catches=set()
    narrow=set()
    pins=set()
    blocked={r["pc"] for r in json.loads((report/"boundaries.json").read_text())}
    comparisons=set()
    arithmetic=set()
    integral=set()
    with names.open("w") as out,graph.open() as rows:
        for line in rows:
            r=json.loads(line)
            if r.get("op")=="fcmp" and r["pc"] not in blocked:
                comparisons.add(r["pc"])
            if r.get("op") in ("fadd","fsub","fmul","fdiv","sitofp","uitofp","fneg") and r["pc"] not in blocked:
                arithmetic.add(r["pc"])
            if r.get("op")=="fptrunc" and r["pc"] not in blocked:
                narrow.add(r["pc"])
            if r.get("callee") in ("llvm.fmuladd.f64","llvm.ceil.f64","llvm.floor.f64","llvm.round.f64") and r["pc"] not in blocked:
                arithmetic.add(r["pc"])
            if (r.get("op")=="fptosi" or r.get("callee")=="llvm.is.fpclass.f64") and r["pc"] not in blocked:
                integral.add(r["pc"])
            if r.get("invariantSize") and r["pc"] not in blocked:
                pins.add(r["pc"])
            if r.get("pointerOnly") and r["pc"] not in blocked:
                catches.add(r["pc"])
            if r.get("fixedOnly") and r["pc"] not in blocked:
                fixed.add(r["pc"])
            if "function" in r:
                print("f",r["entry"],r["symbol"],file=out)
            if "global" in r:
                print("g",r["global"],r["symbol"],file=out)
        for key,api in json.loads((report/"qt-contracts.json").read_text()).items():
            print("q",key,api["name"],file=out)
            for pc in api["calls"]:
                snapshot.add(pc)
        for key,api in json.loads((report/"library-contracts.json").read_text()).items():
            print("l",key,api["name"],file=out)
            libraries.update(api["calls"])
    def extract(file,expected,*flags):
        with names.open() as source,(report/file).open("w") as out:
            subprocess.run([reader,*flags,bitcode],stdin=source,stdout=out,check=True)
        stream=bytearray()
        count=len(expected)
        with (report/file).open() as rows:
            for line in rows:
                pc,*fields=map(int,line.split())
                if pc not in expected:
                    raise ValueError(f"{file}: unexpected or duplicate projection at {pc}")
                expected.remove(pc)
                for word in (pc,len(fields),*fields):
                    if not 0<=word<1<<32:
                        raise ValueError(f"{file}: field overflow")
                    stream.extend(40+((word>>(5*k))&31) for k in range(7))
        if expected:
            raise ValueError(f"{file}: missing projection at {min(expected)}")
        return count,stream.decode("ascii")
    count,stream=extract("qt-abi.txt",snapshot)
    if not count:
        raise ValueError("Empty Qt projection")
    npins,pin_stream=extract("invariants.txt",pins,"--invariants")
    nnarrow,narrow_stream=extract("narrow.txt",narrow,"--narrow")
    ncatches,catch_stream=extract("catch-abi.txt",catches,"--catch")
    nfixed,fixed_stream=extract("direct-abi.txt",fixed,"--fixed")
    nlib,lib=extract("library-abi.txt",libraries,"--libraries")
    nfp,fp=extract("comparisons.txt",comparisons,"--comparisons")
    nmath,math=extract("arithmetic.txt",arithmetic,"--arithmetic")
    nint,ints=extract("integer-fp.txt",integral,"--integer-fp")
    with (report/"NativeCodec.v").open("a") as dest:
        dest.write('Definition reference:PrimString.string:="'+stream+'"%pstring.\n')
        dest.write('Definition integerReference:PrimString.string:="'+ints+'"%pstring.\n')
        dest.write('Definition pinReference:PrimString.string:="'+pin_stream+'"%pstring.\n')
        dest.write('Definition narrowReference:PrimString.string:="'+narrow_stream+'"%pstring.\n')
        dest.write('Definition catchReference:PrimString.string:="'+catch_stream+'"%pstring.\n')
        dest.write('Definition fixedReference:PrimString.string:="'+fixed_stream+'"%pstring.\n')
        dest.write('Definition libReference:PrimString.string:="'+lib+'"%pstring.\n')
        dest.write('Definition mathReference:PrimString.string:="'+math+'"%pstring.\n')
        dest.write('Definition fpReference:PrimString.string:="'+fp+'"%pstring.\n')
        dest.write('''Definition word (ref:PrimString.string) pos:=offset ref pos 7%nat.
Fixpoint flatten (a:list Arg):list Id:=match a with nil=>nil
 | h::r=>kind h::bits h::lo h::hi h::flatten r end.
Fixpoint identical ref pos (xs:list Id) n:=match xs with
 | nil=>I.eqb n 0
 | h::r=>if I.eqb h (word ref pos) then identical ref (I.add pos 7) r (I.sub n 1) else false end.
Fixpoint abiCheck ref (kind_:Tag) (k:nat) (base stop:Id):bool:=match k with
 | O=>I.eqb base stop
 | S n=>match fetch image (word ref base) with
   | None=>false
   | Some op=>match kind_,opcode op with
     | Op_protect,Op_protect | Op_narrow,Op_narrow | Op_catch,Op_catch | Op_call,Op_call | Op_call,Op_invoke | Op_library,Op_library | Op_qt,Op_qt | Op_fcmp,Op_fcmp | Op_fmath,Op_fmath | Op_fpint,Op_fpint=>let size:=word ref (I.add base 7) in
       let start:=I.add base 14 in
       let data:=block op::dst op::width op::x op::y op::z op::flatten (args op) in
       if identical ref start data size then abiCheck ref kind_ n (I.add start (I.mul 7 size)) stop
       else false
     | _,_=>false end end end.
''')
        dest.write(f"""Definition loadedImage :=
 if abiCheck reference Op_qt (small {count}) 0 (PrimString.length reference) then
   if abiCheck fpReference Op_fcmp (small {nfp}) 0 (PrimString.length fpReference) then
     if abiCheck mathReference Op_fmath (small {nmath}) 0 (PrimString.length mathReference) then
       if abiCheck integerReference Op_fpint (small {nint}) 0 (PrimString.length integerReference) then
         if abiCheck libReference Op_library (small {nlib}) 0 (PrimString.length libReference) then
           if abiCheck fixedReference Op_call (small {nfixed}) 0 (PrimString.length fixedReference) then
             if abiCheck catchReference Op_catch (small {ncatches}) 0 (PrimString.length catchReference) then
               if abiCheck narrowReference Op_narrow (small {nnarrow}) 0 (PrimString.length narrowReference) then
                 if abiCheck pinReference Op_protect (small {npins}) 0 (PrimString.length pinReference) then Some image else None
               else None
             else None
           else None
         else None
       else None
     else None
   else None
 else None.
Theorem loaded:loadedImage=Some image.
Proof. vm_compute. reflexivity. Qed.
""")
    return count,nfp,nmath+nint+nnarrow,nlib,nfixed,ncatches,npins
