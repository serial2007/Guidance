"""Enumerate editor cases by rank. See tests/body-enumeration.md."""
import argparse
import hashlib
import json
from math import isqrt
import os
from pathlib import Path
import subprocess
import tempfile


def split(rank, left=None, right=None):
    """Bijection onto a rectangle, an infinite strip, or N x N."""
    if right is not None:
        return divmod(rank, right)
    if left is not None:
        b, a = divmod(rank, left)
        return a, b
    d = (isqrt(8 * rank + 1) - 1) // 2
    a = rank - d * (d + 1) // 2
    return a, d - a


def word(rank, alphabet):
    # Empty word is zero. Bijective digits 1..N, shortest words first.
    n = len(alphabet) if alphabet is not None else 0x110000 - 0x800
    result = []
    while rank:
        rank, i = divmod(rank - 1, n)
        result.append(alphabet[i] if alphabet is not None else chr(i if i < 0xd800 else i + 0x800))
    return result[::-1]


def size(n, depth):
    if depth is None:
        return None
    return depth + 1 if n == 1 else (n ** (depth + 1) - 1) // (n - 1)


def sequence(rank, ops, alphabet, vary):
    if not vary:
        return word(rank, ops)
    # For a parameterized command, pair the preceding sequence and its
    # argument. Both ranks are strictly smaller than the original rank.
    result = []
    while rank:
        rank, i = divmod(rank - 1, len(ops))
        op = ops[i]
        if op.startswith(("text:", "paste:", "preedit:", "commit:")):
            rank, arg = split(rank)
            op = op.partition(":")[0] + ":" + "".join(word(arg, alphabet))
        elif op.startswith("select:"):
            rank, arg = split(rank)
            first, last = split(arg)
            op = f"select:{first}:{last}"
        result.append(op)
    return result[::-1]


def fixture(commands):
    """Prepare the first command, leaving subsequent operations stateful."""
    first = commands[0] if commands else ""
    text, prefix = "中文测试\n\n第二段中文", []
    if first.startswith("表格/"):
        text, prefix = "| A | B |\n|---|---|\n| 1 | 2 |", ["select:1:1"]
    elif first.startswith("代码块操作/"):
        text, prefix = "~~~\nabc\n~~~", ["select:1:1"]
    elif first.startswith("格式/") or first == "插入/链接":
        prefix = ["select:0:2"]
    elif first in ("undo", "编辑/撤销", "redo", "编辑/重做"):
        prefix = ["text:中"]
        if first in ("redo", "编辑/重做"):
            prefix.append("undo")
    elif first.startswith("编辑/复制") or first == "编辑/剪切":
        prefix = ["select:0:2"]
    elif first == "编辑/粘贴格式":
        prefix = ["select:0:2", "格式/文字样式/加粗", "编辑/复制格式", "select:2:4"]
    elif first.startswith("编辑/粘贴"):
        prefix = ["select:0:2", "编辑/复制", "end"]
    return {"text": text, "ops": prefix + commands}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--exe", type=Path, default=Path("build/tests/GuidanceProbes.exe"))
    p.add_argument("--catalog", action="store_true")
    source = p.add_mutually_exclusive_group()
    source.add_argument("--text", default="- 正文")
    source.add_argument("--text-file", type=Path)
    source.add_argument("--alphabet")
    source.add_argument("--unicode", action="store_true")
    source.add_argument("--fixtures", action="store_true", help="prepare context for the first command")
    p.add_argument("--ops", type=json.loads, help="JSON list of operation names")
    p.add_argument("--prefix", type=json.loads, default=[], help="fixed setup operations")
    p.add_argument("--vary-input", action="store_true", help="also enumerate operation arguments")
    p.add_argument("--depth", type=int)
    p.add_argument("--max-text", type=int)
    p.add_argument("--start", type=int)
    p.add_argument("--limit", type=int)
    p.add_argument("--checkpoint", type=Path)
    p.add_argument("--log", type=Path)
    p.add_argument("--timeout", type=float, default=30)
    args = p.parse_args()
    if args.vary_input and args.depth is not None:
        p.error("--vary-input uses unbounded sequence ranks; specify --limit instead of --depth")
    if any(x is not None and x < 0 for x in (args.depth, args.max_text, args.start, args.limit)):
        p.error("bounds must be nonnegative")
    if args.alphabet == "" or (args.alphabet and len(set(args.alphabet)) != len(args.alphabet)):
        p.error("use distinct characters and a nonempty alphabet")
    if args.max_text is not None and not (args.unicode or args.alphabet):
        p.error("--max-text requires --alphabet or --unicode")
    if args.checkpoint and args.checkpoint.exists() and args.start is not None:
        p.error("use a new checkpoint for --start")
    exe = args.exe.resolve()
    with tempfile.TemporaryDirectory() as temp:
        case = Path(temp) / "case.json"
        output = Path(str(case) + ".result")
        env = dict(os.environ, GUIDANCE_PROBE="body-sequence-probe",
                   GUIDANCE_BODY_CASE=str(case), QT_QPA_PLATFORM="offscreen")

        def probe(data):
            output.unlink(missing_ok=True)
            case.write_text(json.dumps(data), encoding="utf-8")
            try:
                child = subprocess.run([exe], env=env, capture_output=True, timeout=args.timeout)
            except subprocess.TimeoutExpired:
                return {"error": "timeout"}
            if not output.exists():
                return {"error": f"probe exited {child.returncode}",
                        "detail": child.stderr.decode(errors="replace")[-500:]}
            result = json.loads(output.read_bytes())
            if child.returncode:
                result.setdefault("error", f"probe exited {child.returncode}")
            return result

        catalog = probe({"catalog": True, "ops": []})
        if "error" in catalog:
            p.error(str(catalog))
        if args.catalog:
            print(json.dumps(catalog, ensure_ascii=False, indent=2))
            return 0
        ops = args.ops if args.ops is not None else catalog["ops"]
        if (not isinstance(ops, list) or not ops or not all(isinstance(o, str) for o in ops)
                or len(ops) != len(set(ops))):
            p.error("expected a nonempty JSON array of distinct operation names")
        if not isinstance(args.prefix, list) or not all(isinstance(o, str) for o in args.prefix):
            p.error("--prefix expects an array of commands")
        if args.vary_input and args.ops is None:
            ops = ops + ["select:0:0"]
        for op in ops + args.prefix:
            if op not in catalog["ops"] and not op.startswith(("text:", "paste:", "commit:", "preedit:", "select:")):
                p.error("unknown operation " + op)
        fixed = args.text_file.read_bytes().decode("utf-8-sig") if args.text_file else args.text
        varying = args.unicode or args.alphabet is not None
        texts = size(len(args.alphabet) if args.alphabet else 0x110000 - 0x800, args.max_text) if varying else 1
        sequences = size(len(ops), args.depth)
        total = None if texts is None or sequences is None else texts * sequences
        if total is None and args.limit is None:
            p.error("unbounded enumeration requires --limit per batch")
        signature = hashlib.sha256(json.dumps([ops, args.prefix, args.vary_input, fixed, args.alphabet, args.unicode,
                                               args.max_text, args.depth, args.fixtures]).encode()).hexdigest()
        start = args.start or 0
        cp = args.checkpoint
        if cp and cp.exists():
            state = json.loads(cp.read_bytes())
            if state["signature"] != signature:
                p.error("checkpoint belongs to a different enumeration")
            start = state["next"]
        end = total if args.limit is None else start + args.limit
        if total is not None:
            end = min(total, end)
        failed = skipped = count = 0
        for rank in range(start, end):
            t, s = split(rank, texts, sequences)
            commands = args.prefix + sequence(s, ops, args.alphabet, args.vary_input)
            data = fixture(commands) if args.fixtures else {
                "text": "".join(word(t, args.alphabet)) if varying else fixed, "ops": commands}
            result = probe(data)
            record = json.dumps(dict(rank=rank, **data, **result))
            if args.log:
                with args.log.open("a", encoding="utf-8") as log:
                    print(record, file=log)
            if "error" in result:
                failed += 1
                print(record, flush=True)
            elif result["skipped"]:
                skipped += 1
            count += 1
            if cp:
                tmp = cp.with_suffix(cp.suffix + ".tmp")
                tmp.write_text(json.dumps({"signature": signature, "next": rank + 1}), encoding="utf-8")
                tmp.replace(cp)
        print(json.dumps(dict(start=start, next=start+count, total=total, cases=count,
                              completed=count-failed-skipped, skipped=skipped, failed=failed)))
        return int(bool(failed))


if __name__ == "__main__":
    raise SystemExit(main())
