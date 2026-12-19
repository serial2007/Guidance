"""Run independent, replayable Qt interaction sequences offscreen."""

import argparse
import collections
import concurrent.futures
import os
from pathlib import Path
import secrets
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("binary", type=Path)
    parser.add_argument("--seed", type=int, default=secrets.randbits(32))
    parser.add_argument("--rounds", type=int, default=40)
    parser.add_argument("--steps", type=int, default=150)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    if min(args.jobs, args.rounds, args.steps) < 1:
        parser.error("jobs, rounds and steps must be positive")
    logdir = Path(tempfile.mkdtemp(prefix="guidance-interactions-"))
    print(f"seed={args.seed} steps={args.steps} logs={logdir}", flush=True)

    def run(i):
        seed = (args.seed + i) % 2**32
        scale = ("1", "1.25", "1.5", "1.75", "2")[seed % 5]
        env = dict(os.environ, QT_QPA_PLATFORM="offscreen", QT_SCALE_FACTOR=scale,
                   GUIDANCE_PROBE="random-interaction-probe", GUIDANCE_SEED=str(seed),
                   GUIDANCE_STEPS=str(args.steps))
        log = logdir / f"{seed}.log"
        with log.open("wb") as output, tempfile.TemporaryDirectory(dir=logdir) as tmp:
            env.update(TMPDIR=tmp, TEMP=tmp, TMP=tmp)
            try:
                result = subprocess.run([args.binary.resolve()], env=env, stdout=output,
                                        stderr=subprocess.STDOUT, timeout=120)
            except subprocess.TimeoutExpired:
                return "timeout"
        if not result.returncode:
            return "passed"
        lines = log.read_text(errors="replace").splitlines()
        return next((line for line in reversed(lines) if line.startswith("FAIL ")),
                    f"exit {result.returncode}")

    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        results = collections.Counter(pool.map(run, range(args.rounds)))
    print(dict(results))
    return int(results["passed"] != args.rounds)


if __name__ == "__main__":
    raise SystemExit(main())
