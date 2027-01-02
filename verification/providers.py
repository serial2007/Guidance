#!/usr/bin/env python3
"""Prepare optional Linux x86-64 library sources for the LLVM capture.

This is separate from the offline verifier. Only the real compiled symbols
can resolve calls. Pin archives and expose every build command in the log.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import shlex
import subprocess

SOURCES={
    "guard.cc":("https://raw.githubusercontent.com/gcc-mirror/gcc/4c5507b1d4e9/libstdc++-v3/libsupc++/guard.cc",
                "fd5043591905846aa670ce42f55a3efeb1e7a936da4a22e1b11e6367b02fb6cd"),
    "glibc-2.44.tar.xz":("https://ftp.gnu.org/gnu/glibc/glibc-2.44.tar.xz",
                         "37f600f2bef3c5e8300147059568b2a2e40a7ad6ccc65ce942556d49429cc667")
}

def run(*cmd,cwd=None):
    argv=list(map(str,cmd))
    print(cwd or Path.cwd(),shlex.join(argv),flush=True)
    subprocess.run(argv,cwd=cwd,check=True)


def prepare(path):
    if platform.machine()!="x86_64" or platform.system()!="Linux":
        raise RuntimeError("These dependency builds target Linux x86-64")
    path.mkdir(parents=True,exist_ok=True)
    os.chdir(path)
    settings=path/"config.json"
    if settings.exists():
        settings.rename(path/"previous.json")
    for name,(url,digest) in SOURCES.items():
        if not Path(name).exists():
            run("curl","--retry","3","--fail","-LsS",url,"-o",name+".part")
            Path(name+".part").replace(name)
        if hashlib.sha256(Path(name).read_bytes()).hexdigest()!=digest:
            raise RuntimeError(f"Source digest mismatch for {name}")
        if name.endswith(".xz"):
            run("tar","xf",name)
    tools=Path(subprocess.check_output(["llvm-config","--bindir"],text=True).strip())
    run(tools/"clang++","-std=gnu++17","-O2","-fPIC","-emit-llvm","-Xclang",
        "-disable-llvm-passes","-gline-tables-only","-c","guard.cc","-o","guard.bc")
    source=path/"glibc-2.44"
    build=path/"glibuild"
    build.mkdir(exist_ok=True)
    run(source/"configure","--prefix=/usr","--disable-werror",cwd=build)
    target=build/"stdlib/cxa_atexit.os"
    run("make","-j3","-C",source/"stdlib",f"objdir={build}",target)
    commands=subprocess.check_output(["make","-n","-W","cxa_atexit.c",f"objdir={build}",target],
                                     cwd=source/"stdlib",text=True)
    line,=[s for s in commands.splitlines() if s.startswith("gcc cxa_atexit.c ")]
    flags=shlex.split(line)
    run(tools/"clang","-emit-llvm","-Xclang","-disable-llvm-passes",*flags[1:flags.index("-o")],
        "-gline-tables-only","-o",path/"atexit.bc",cwd=source/"stdlib")
    result=dict(sources=SOURCES,
                runtime={str(path/bc):hashlib.sha256(Path(bc).read_bytes()).hexdigest()
                         for bc in ("guard.bc","atexit.bc")})
    settings.write_text(json.dumps(result,indent=2)+"\n")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--build",type=Path,default=Path(__file__).resolve().parents[1]/"build/verification")
    prepare(cli.parse_args().build.resolve()/"providers")
