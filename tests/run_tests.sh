#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build/tmp
export TMPDIR="$PWD/build/tmp"
cmake -S . -B build -DGUIDANCE_BUILD_TESTS=ON
args=()
targets=()
if (( $# )); then
  targets=(--target Guidance)
  for name in "$@"; do
    if [[ $name != cli ]]; then
      targets+=("$name")
    fi
  done
  pattern=$(IFS='|'; echo "$*")
  args=(-R "^($pattern)$")
fi
cmake --build build --parallel "${JOBS:-4}" "${targets[@]}"
ctest --test-dir build --output-on-failure "${args[@]}"
