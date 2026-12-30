"""Offline equal-text zoom comparison. Run outside CTest in a Release build.

    cmake -S . -B build -DGUIDANCE_BUILD_TESTS=ON -DCMAKE_BUILD_TYPE=Release
    cmake --build build --target GuidanceBench
    python3 tests/zoom_benchmark.py --output build/zoom.json

Use --code FILE --plain FILE --anchor TEXT for independent local fixtures.
The anchor must be unique, visible and at the same position in both bodies.
The default sample is generated from scratch. The report contains timings
and digests, never document contents. At every display scale, equal counts
of valid gestures must take at most twice as long, in total, with code as
with ordinary text. Elapsed time is measured through the first valid paint.
The first 12 events of each run visit new sizes (cold); the remaining 36
revisit them (warm). These groups and percentiles are diagnostics. Only
the complete run at each scale determines the result. Exit 0 passes, 1
misses the limit, and 2 indicates an invalid measurement.
"""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
from statistics import median
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
MAX_ELAPSED_RATIO = 2
MATCH = ("version", "qt", "platform", "dpr", "logicalDpi", "viewportWidth", "viewportHeight",
         "codeFamily", "bodyFamily", "textUnits", "textCharacters", "textSha256", "paragraphs",
         "anchorRow", "anchorPosition", "anchorX", "anchorY", "initialZoom", "windowed")


def generated():
    anchor = "队列计时"
    prefix = "".join(f"记录 {i:05d}　输入端定时获取缓冲区水位，输出端按顺序消费请求。"
                     "空闲时段保留所有待处理的任务，重新连接后从上一次确认的位置继续。\n\n"
                     for i in range(14400))
    suffix = "\n\n" + ("本批记录已经写入。下一批数据来自第二组采样通道。\n\n" * 800)
    inline = "队列 ID、校验位与单价"
    lines = [
        "# 按通道归并数据并保留原始顺序",
        "def ordered(stream):",
        "    result = sorted(stream, key=lambda event: event.clock)",
        "    return [(event.channel, event.clock, event.value) for event in result]",
        "",
        'caption = "通道状态 <b>sampling</b> **原始电压**"',
        'packet = {"sequence": 327, "source": "local", "samples": [12.07, 11.19, 31.74, 27.19, 17.52, 8.39, 23.68, 15.64]}',
    ]
    raw = "\n".join(lines)
    # Protect the prose spelling of markup and account for the extra LF
    # between Markdown paragraphs. The C++ worker hashes the actual result.
    plain = "".join(f"&#{ord(c)};" if c in "#*[]<>" else c for c in raw)
    plain = plain.replace("\n\n", "\n\n\n")

    def document(label, content):
        return (prefix + "##### " + anchor + "\n\n按" + label + "分组，时间戳使用本地时钟。\n\n"
                "通道\t序号\t单位\t读数\n\n###### 数据整理\n\n" + content + suffix)

    return {"code": document("`" + inline + "`", "~~~python\n" + raw + "\n~~~"),
            "plain": document(inline, plain)}, anchor


def collect(executable, source, anchor, role, scale):
    with tempfile.TemporaryDirectory(prefix="guidance-bench-") as profile:
        env = {k: v for k, v in os.environ.items()
               if not k.startswith(("QT_", "GUIDANCE_", "XDG_"))
               and k not in {"DISPLAY", "WAYLAND_DISPLAY", "DBUS_SESSION_BUS_ADDRESS"}}
        env.update(HOME=profile, XDG_CONFIG_HOME=profile, XDG_CACHE_HOME=profile,
                   XDG_DATA_HOME=profile, XDG_RUNTIME_DIR=profile, TMPDIR=profile,
                   QT_QPA_PLATFORM="offscreen", QT_SCALE_FACTOR=str(scale),
                   GUIDANCE_PROBE="zoom-benchmark")
        request = {"markdown": source, "anchor": anchor, "code": role == "code"}
        process = subprocess.run([executable], env=env, cwd=profile,
                                 input=json.dumps(request, ensure_ascii=False).encode(),
                                 capture_output=True, timeout=180)
        if not process.stdout:
            raise ValueError(f"Worker produced no data (exit {process.returncode})")
        result = json.loads(process.stdout)
        result["exitCode"] = process.returncode
        return result


def validate(result, source, scale, baseline):
    if result["exitCode"] or "error" in result:
        raise ValueError(result.get("error", "Worker failed"))
    if result["sourceSha256"] != hashlib.sha256(source.encode()).hexdigest():
        raise ValueError("Source digest mismatch")
    if not math.isclose(result["dpr"], scale, abs_tol=.001):
        raise ValueError("Actual display scale differs from the requested scale")
    for key in MATCH:
        if baseline[key] != result[key]:
            raise ValueError(f"Unmatched controls: {key}")
    if not math.isclose(result["initialZoom"], 22 / 12, abs_tol=1e-6):
        raise ValueError("Unexpected initial zoom")
    if len(result["frames"]) != 48:
        raise ValueError("Missing gesture")
    for i, frame in enumerate(result["frames"]):
        up = (i // 12) % 2 == 0
        expected = (22 + (i % 12 + 1 if up else 11 - i % 12)) / 12
        if (frame["delta"] != (.08 if up else -.08)
                or not math.isclose(frame["zoom"], expected, abs_tol=1e-6)
                or not 0 < frame["firstPaintNs"] <= frame["settledNs"]):
            raise ValueError(f"Missing or invalid frame {i}")


def stats(rows):
    times = sorted(row["firstPaintNs"] for row in rows)
    return {"events": len(times), "medianMs": median(times) / 1e6,
            "p95Ms": times[math.ceil(.95 * len(times)) - 1] / 1e6,
            "p99Ms": times[math.ceil(.99 * len(times)) - 1] / 1e6,
            "peakMs": max(times) / 1e6, "framesPerSecond": len(times) * 1e9 / sum(times),
            "firstPaintNs": sum(times), "handlerNs": sum(r["handlerNs"] for r in rows),
            "paintNs": sum(r["paintNs"] for r in rows),
            "settledNs": sum(r["settledNs"] for r in rows)}


def summarize(runs):
    result = {}
    for name, region in (("cold", slice(12)), ("warm", slice(12, None)), ("all", slice(None))):
        pair = {role: stats([f for r in runs if r["role"] == role for f in r["frames"][region]])
                for role in ("code", "plain")}
        code, plain = pair["code"], pair["plain"]
        if code["events"] != plain["events"]:
            raise ValueError("Unequal sample counts")
        pair["latencyRatios"] = {key: code[key] / plain[key] for key in ("medianMs", "p95Ms", "p99Ms", "peakMs")}
        pair["elapsedRatio"] = code["firstPaintNs"] / plain["firstPaintNs"]
        pair["throughputRatio"] = plain["firstPaintNs"] / code["firstPaintNs"]
        pair["meetsTarget"] = code["firstPaintNs"] <= MAX_ELAPSED_RATIO * plain["firstPaintNs"]
        result[name] = pair
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--binary", type=Path, default=ROOT / "build/tests/GuidanceBench")
    parser.add_argument("--scales", nargs="+", type=float, default=[1.25, 1.65])
    parser.add_argument("--rounds", type=int, default=3)
    parser.add_argument("--code", type=Path)
    parser.add_argument("--plain", type=Path)
    parser.add_argument("--anchor")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.rounds < 1 or any(not math.isfinite(s) or s <= 0 for s in args.scales):
        parser.error("rounds and scales must be positive")
    if any((args.code, args.plain, args.anchor)) and not all((args.code, args.plain, args.anchor)):
        parser.error("--code, --plain and --anchor must be supplied together")
    if args.output and args.output.resolve() in {p.resolve() for p in (args.code, args.plain, args.binary) if p}:
        parser.error("output must be separate from inputs and executable")
    report = {"metric": "gesture_to_first_paint", "maxElapsedRatio": MAX_ELAPSED_RATIO,
              "rounds": args.rounds, "display": [], "valid": False, "meetsTarget": False}
    try:
        binary = args.binary.resolve(strict=True)
        report["binarySha256"] = hashlib.sha256(binary.read_bytes()).hexdigest()
        if args.code:
            sources = {role: getattr(args, role).read_text(encoding="utf-8") for role in ("code", "plain")}
            anchor = args.anchor
        else:
            sources, anchor = generated()
        for scale in args.scales:
            runs = []
            group = {"scale": scale, "runs": runs}
            report["display"].append(group)
            for repetition in range(args.rounds):
                order = ("plain", "code") if repetition % 2 else ("code", "plain")
                for role in order:
                    result = collect(binary, sources[role], anchor, role, scale)
                    runs.append(dict(result, role=role, round=repetition + 1))
                    validate(result, sources[role], scale, runs[0])
            group["metrics"] = summarize(runs)
            group["meetsTarget"] = group["metrics"]["all"]["meetsTarget"]
        report["valid"] = True
        report["meetsTarget"] = all(group["meetsTarget"] for group in report["display"])
    except OSError as exc:
        report["error"] = exc.strerror
    except subprocess.TimeoutExpired:
        report["error"] = "Worker timeout"
    except (ValueError, KeyError) as exc:
        report["error"] = str(exc)
    output = json.dumps(report, ensure_ascii=False, indent=2)
    if args.output:
        args.output.write_text(output + "\n", encoding="utf-8")
    else:
        print(output)
    return 2 if not report["valid"] else int(not report["meetsTarget"])


if __name__ == "__main__":
    sys.exit(main())
