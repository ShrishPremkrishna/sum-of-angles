#!/usr/bin/env bash
# Clean build with warnings as errors, comparison of statements and axioms with audit.txt, a check that
# the 39 cover files are what the two generators write, and a second pass through the kernel.
# About three hours of processor time, nearly all of it for the cover files, which are checked twice.
#   LEAN_PACKAGE_DIR=/path/to/.lake/packages JOBS=4 ./check.sh
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_PACKAGE_DIR:?set LEAN_PACKAGE_DIR to the .lake/packages folder with Mathlib}"
export LEAN_PACKAGE_DIR
sources=$(find AngleSum -name '*.lean' | sort)
if grep -nwE 'sorry|admit|axiom|native_decide|unsafe|implemented_by|extern' $sources; then
  echo "found a disallowed shortcut" >&2; exit 1
fi
rm -rf .lake/direct .lake/cover .lake/low
mkdir -p .lake
python3 generate_certificate.py .lake/cover
diff -r .lake/cover AngleSum/Cover
python3 generate_low_dimensions.py .lake/low
diff -r .lake/low AngleSum/AllMeasures/Cover
make -j"${JOBS:-2}" WERROR=1 | tee .lake/build.log
grep -vE '^built ' .lake/build.log | diff -u audit.txt -
libs=$(printf '%s:' "$LEAN_PACKAGE_DIR"/*/.lake/build/lib/lean)
lean=$(command -v lean || echo "$HOME/.elan/bin/lean")
export LEAN_PATH=".lake/direct:$libs" CHECKER="${lean%lean}leanchecker" TOOLCHAIN="+$(cat lean-toolchain)"
echo "$sources" | sed 's/\.lean$//; s|/|.|g' | xargs -P "${JOBS:-2}" -I{} \
  sh -c '"$CHECKER" "$TOOLCHAIN" "$1" && echo "kernel accepts $1"' sh {}
echo PASS
