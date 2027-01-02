"""Materialize each real translation unit of the Guidance target as LLVM IR."""
import concurrent.futures
import hashlib
import json
from pathlib import Path
import shlex
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def commands(build):
    commands = subprocess.check_output(["ninja", "-t", "commands", "Guidance"],
                                       text=True, cwd=build).splitlines()
    result = []
    for line in commands:
        args = shlex.split(line)
        if "-c" not in args:
            continue
        if not Path(args[0]).name.startswith("clang++") or "-o" not in args:
            raise RuntimeError(f"Unmodeled compiler invocation: {line}")
        source = Path(args[args.index("-c")+1])
        if not source.is_absolute():
            source = (build/source).resolve()
        flags = []
        tokens = iter(args)
        for tok in tokens:
            if tok in ("-MT", "-MF", "-MQ", "-o"):
                next(tokens)
            elif tok not in ("-MD", "-MMD"):
                flags.append(tok)
        result.append((source, flags))
    if not result:
        raise RuntimeError("No production translation unit")
    return result


def emit(build, out, jobs):
    out.mkdir(parents=True, exist_ok=True)
    def materialize(item):
        index, (path,args) = item
        name = f"{index:03d}-{path.name}"
        target = out/(name+".bc")
        # Preserve preprocessing, target ABI, macro definitions and overloads.
        # Capture before LLVM inlining or DCE can erase a source boundary.
        cmd = [*args, "-emit-llvm", "-Xclang", "-disable-llvm-passes",
               "-gline-tables-only", "-o", str(target)]
        with (out/(name+".log")).open("w") as log:
            subprocess.run(cmd,check=True,cwd=build,stdout=log,stderr=subprocess.STDOUT)
        print(f"IR {index+1} {path.name}",flush=True)
        return {"unit":name,"source":str(path),"command":cmd,
                "digest":hashlib.sha256(target.read_bytes()).hexdigest()}
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        units=list(pool.map(materialize,enumerate(commands(build))))
    (out/"units.json").write_text(json.dumps(units,indent=1)+"\n")
    return units


if __name__=="__main__":
    import sys
    emit(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), int(sys.argv[3]))
