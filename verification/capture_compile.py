"""CMake compiler launcher confined to the dedicated verification build."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()


def compile_one(plugin,cmd):
    if "-c" not in cmd or "-o" not in cmd:
        return subprocess.call(cmd)
    obj=Path(cmd[cmd.index("-o")+1]).resolve()
    receipt=Path(str(obj)+".guidance.json")
    with tempfile.TemporaryDirectory(dir=obj.parent,prefix="capture-") as td:
        temp=Path(td)/"module"
        flags=[*cmd,"-gline-tables-only",f"-fpass-plugin={plugin}"]
        result=subprocess.run(flags,env={**os.environ,"GUIDANCE_IR_DEST":str(temp)})
        if result.returncode:
            return result.returncode
        metadata=dict(command=cmd,compiler_command=flags,plugin=digest(plugin),object=digest(obj))
        for phase in ("front","back"):
            suffix=f".{phase}.bc"
            bc=Path(str(temp)+suffix)
            if not bc.is_file():
                raise RuntimeError(f"No {phase} module for {obj.name}")
            metadata[phase]=digest(bc)
            bc.replace(str(obj)+suffix)
        record=Path(td)/"receipt"
        record.write_text(json.dumps(metadata,indent=1)+"\n")
        record.replace(receipt)
    return 0


if __name__=="__main__":
    sys.exit(compile_one(Path(sys.argv[1]),sys.argv[2:]))
