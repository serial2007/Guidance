#!/usr/bin/env bash
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
mkdir -p build/tmp build/tests
JOBS="${JOBS:-4}"
QT_PKGS="Qt6Widgets Qt6Svg Qt6PrintSupport Qt6Network Qt6Qml Qt6Gui Qt6Core Qt6Test"
QT_FLAGS="$(pkg-config --cflags --libs $QT_PKGS)"
OBJS=(
  build/CMakeFiles/Guidance.dir/Guidance_autogen/mocs_compilation.cpp.o
  build/CMakeFiles/Guidance.dir/third_party/qmarkdowntextedit/qmarkdowntextedit.cpp.o
  build/CMakeFiles/Guidance.dir/third_party/qmarkdowntextedit/markdownhighlighter.cpp.o
  build/CMakeFiles/Guidance.dir/third_party/qmarkdowntextedit/qownlanguagedata.cpp.o
  build/CMakeFiles/Guidance.dir/third_party/qmarkdowntextedit/qplaintexteditsearchwidget.cpp.o
  build/CMakeFiles/Guidance.dir/Guidance_autogen/EWIEGA46WW/qrc_resources.cpp.o
  build/CMakeFiles/Guidance.dir/Guidance_autogen/RUO4BMIZ23/qrc_media.cpp.o
)
echo "[1/3] Building Guidance objects..."
if ! cmake --build build -j"$JOBS" > build/tmp/tests-build.log 2>&1; then
  cat build/tmp/tests-build.log
  exit 1
fi
PROBES=()
while IFS= read -r f; do PROBES+=("$f"); done < <(find tests/probes -maxdepth 1 -name '*.cpp' | sort)
echo "[2/3] Compiling ${#PROBES[@]} testcases..."
# OBJS cannot be exported by name easily in bash; inline via printf
OBJ_STR="${OBJS[*]}"
export ROOT QT_FLAGS JOBS OBJ_STR
compile_one() {
  local src="$1"
  local name; name="$(basename "$src" .cpp)"
  local out="$ROOT/build/tests/$name"
  local log="$ROOT/build/tmp/tests-compile-$name.log"
  read -r -a objs <<< "$OBJ_STR"
  if g++ -std=c++17 -fPIC -O1 -DQT_GUI_LIB -DQT_WIDGETS_LIB -DQT_CORE_LIB \
      -I "$ROOT" -I "$ROOT/build/Guidance_autogen/include" \
      -I "$ROOT/third_party/qmarkdowntextedit" \
      -I /usr/include/qt6/QtGui/6.12.1 \
      -I /usr/include/qt6/QtGui/6.12.1/QtGui \
      -I /usr/include/qt6/QtCore/6.12.1 \
      -I /usr/include/qt6/QtCore/6.12.1/QtCore \
      "$src" "${objs[@]}" -o "$out" $QT_FLAGS -licui18n -licuuc -ldl >"$log" 2>&1; then
    return 0
  fi
  echo "COMPILE_FAIL $name"
  grep -n 'error:' "$log" | head -10
  return 1
}
export -f compile_one
printf '%s\n' "${PROBES[@]}" | xargs -P "$JOBS" -I{} bash -c 'compile_one "$@"' _ {}
compile_rc=$?
if [ $compile_rc -ne 0 ]; then exit 1; fi
echo "[3/3] Running testcases..."
python3 tests/make_corpus.py build/tmp/corpus > build/tmp/tests-corpus.log
failed=0
for src in "${PROBES[@]}"; do
  name="$(basename "$src" .cpp)"
  out="build/tests/$name"
  if [ ! -x "$out" ]; then echo "SKIP $name (not compiled)"; failed=1; continue; fi
  log="build/tmp/tests-run-$name.log"
  if TMPDIR="$ROOT/build/tmp" GUIDANCE_CORPUS_DIR="$ROOT/build/tmp/corpus" QT_QPA_PLATFORM=offscreen timeout 240 "$out" >"$log" 2>&1; then
    echo "PASS $name"
  else
    rc=$?
    echo "FAIL $name (exit $rc)"
    tail -25 "$log"
    failed=1
  fi
done
if [ $failed -ne 0 ]; then
  echo "Some testcases failed."
  exit 1
fi
echo "All ${#PROBES[@]} testcases passed."
