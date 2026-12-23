#!/usr/bin/env bash
# Clean build of this folder with warnings as errors, its statements and axioms against audit.txt, and
# a second pass of its files through the kernel. About half a minute; the interval covers are not needed.
#   LEAN_PACKAGE_DIR=/path/to/.lake/packages ./check.sh
set -euo pipefail
cd "$(dirname "$0")/../.."
: "${LEAN_PACKAGE_DIR:?set LEAN_PACKAGE_DIR to the .lake/packages folder with Mathlib}"
export LEAN_PACKAGE_DIR
if grep -nwE 'sorry|admit|axiom|native_decide|unsafe|implemented_by|extern' AngleSum/ManyLines/*.lean; then
  echo "found a disallowed shortcut" >&2; exit 1
fi
rm -rf .lake/direct/AngleSum/ManyLines
make -j"${JOBS:-2}" WERROR=1 .lake/direct/AngleSum/ManyLines/Main.olean
libs=$(printf '%s:' "$LEAN_PACKAGE_DIR"/*/.lake/build/lib/lean)
lean=$(command -v lean || echo "$HOME/.elan/bin/lean")
export LEAN_PATH=".lake/direct:$libs"
toolchain="+$(cat lean-toolchain)"
printf '%s\n' 'import AngleSum.ManyLines.Main' 'open FejesToth FejesToth.ManyLines' \
  'example : EnergyBound := energyBound' 'example : AngleMaximum := angleMaximum' \
  'example : AngleValue := angleValue' '#print h' '#print K' '#print pairSum' '#print repeated' \
  '#print EnergyBound' '#print AngleMaximum' '#print AngleValue' '#check @triple_scalar' \
  '#print axioms energyBound' '#print axioms angleMaximum' '#print axioms angleValue' \
  '#print axioms triple_scalar' > .lake/many-lines-audit.lean
"$lean" "$toolchain" -DwarningAsError=true .lake/many-lines-audit.lean > .lake/many-lines-audit.txt
diff -u AngleSum/ManyLines/audit.txt .lake/many-lines-audit.txt
export CHECKER="${lean%lean}leanchecker" TOOLCHAIN="$toolchain"
printf 'AngleSum.ManyLines.%s\n' Statements LemmaU Smoothing Triples Induction Main |
  xargs -P "${JOBS:-2}" -I{} sh -c '"$CHECKER" "$TOOLCHAIN" "$1" && echo "kernel accepts $1"' sh {}
echo PASS
