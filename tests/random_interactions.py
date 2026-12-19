"""Run independent, replayable Qt interaction sequences offscreen."""

import argparse
import concurrent.futures
import itertools
import math
import os
from pathlib import Path
import secrets
import subprocess
import tempfile
import time


SCALES = ("1", "1.25", "1.5", "1.75", "2")


def after_batch(results, missing, logdir, steps):
    """Count adjacent operations within successful sessions, never across seeds."""
    failures = {}
    for seed, error in results:
        if error:
            failures.setdefault(error, seed)
            continue
        lines = (logdir / f"{seed}.log").read_text(errors="replace").splitlines()
        fields = dict(line.split("=", 1) for line in lines
                      if line.startswith(("operations=", "trace=")))
        operations = set(fields.get("operations", "").split())
        trace = fields.get("trace", "").split()
        if not operations or len(trace) != steps or not operations.issuperset(trace):
            raise SystemExit(f"Invalid coverage trace: {seed}.log; rebuild GuidanceProbes")
        if not missing:
            pairs = set(itertools.product(operations, repeat=2))
            missing.update({scale: pairs.copy() for scale in SCALES})
        missing[SCALES[seed % len(SCALES)]].difference_update(zip(trace, trace[1:]))
    return failures


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("binary", type=Path)
    parser.add_argument("--seed", type=int, default=secrets.randbits(32))
    parser.add_argument("--rounds", type=int, help="replay an exact number of consecutive seeds")
    parser.add_argument("--minutes", type=float, default=20, help="wall-clock budget including replays")
    parser.add_argument("--steps", type=int, default=150)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    if min(args.jobs, args.steps, args.rounds if args.rounds is not None else 1) < 1:
        parser.error("jobs, rounds and steps must be positive")
    if not args.rounds and args.steps < 2:
        parser.error("adaptive coverage requires at least two steps")
    if not math.isfinite(args.minutes) or args.minutes <= 0:
        parser.error("minutes must be positive and finite")
    deadline = time.monotonic() + args.minutes * 60
    logdir = Path(tempfile.mkdtemp(prefix="guidance-interactions-"))
    print(f"seed={args.seed} steps={args.steps} logs={logdir}", flush=True)

    def run(seed, replay=False):
        scale = SCALES[seed % len(SCALES)]
        env = dict(os.environ, QT_QPA_PLATFORM="offscreen", QT_SCALE_FACTOR=scale,
                   GUIDANCE_PROBE="random-interaction-probe", GUIDANCE_SEED=str(seed),
                   GUIDANCE_STEPS=str(args.steps))
        log = logdir / (f"{seed}.replay.log" if replay else f"{seed}.log")
        with log.open("wb") as output, tempfile.TemporaryDirectory(dir=logdir) as tmp:
            env.update(TMPDIR=tmp, TEMP=tmp, TMP=tmp)
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                return seed, "budget exhausted"
            try:
                result = subprocess.run([args.binary.resolve()], env=env, stdout=output,
                                        stderr=subprocess.STDOUT, timeout=min(remaining, 120))
            except subprocess.TimeoutExpired:
                return seed, "budget exhausted" if remaining <= 120 else "timeout"
        if not result.returncode:
            return seed, None
        lines = log.read_text(errors="replace").splitlines()
        return seed, next((line for line in reversed(lines) if line.startswith("FAIL ")),
                          f"exit {result.returncode}")

    missing = {}
    seed = args.seed % 2**32
    count = batches = 0
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        while time.monotonic() < deadline:
            batch = []
            size = min(args.jobs, args.rounds - count) if args.rounds else args.jobs
            while len(batch) < size:
                if args.rounds or not missing or missing[SCALES[seed % len(SCALES)]]:
                    batch.append(seed)
                seed = (seed + 1) % 2**32
            results = list(pool.map(run, batch))
            failures = after_batch(results, missing, logdir, args.steps)
            count += len(batch)
            batches += 1
            gaps = {scale: len(pairs) for scale, pairs in missing.items()}
            with (logdir / "batches.log").open("a") as report:
                print(f"batch={batches} seeds={batch} missing={gaps} failures={failures}", file=report)
            if failures:
                # Retain the original failure even when a timing issue disappears on replay.
                for error, failed in failures.items():
                    replay = "skipped"
                    if not args.rounds and time.monotonic() < deadline:
                        _, repeat = run(failed, replay=True)
                        replay = repeat or "passed"
                    print(f"seed={failed} error={error} replay={replay}")
                return 1 if set(failures) != {"budget exhausted"} else 124
            if count == args.rounds or (not args.rounds and not any(gaps.values())):
                print(f"passed={count} batches={batches} steps={count * args.steps} missing={gaps}")
                return 0
    print(f"budget exhausted after {count} runs; see {logdir}")
    return 124


if __name__ == "__main__":
    raise SystemExit(main())
