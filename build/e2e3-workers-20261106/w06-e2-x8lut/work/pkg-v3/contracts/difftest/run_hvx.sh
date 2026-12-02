#!/bin/bash
# HVX instruction-level differential test (evidence, not proof), re-run by proof/check.py.
# Real instruction (QEMU hexagon v67, 128-byte HVX) vs the Coq named functions of contracts/HvxModel.v (library HvxL)
# and proof/bridge/hvx/HvxLutCore.v (HvxP, whole-block composition). Libraries are compiled fresh into <out>/lib;
# the Coq data files Dt_*.v are regenerated from the QEMU output on every run.
# usage: run_hvx.sh <out-dir>   (needs QCP_COQ_FLAGS: run under .local/qcp/env-exec.sh). Exit 0 iff every test has
# mismatches=0, coqc rc=0 and all three negative controls report mismatches > 0.  Writes <out>/results.txt.
set -u
D="$(cd "$(dirname "$0")" && pwd)"
PKG="$(cd "$D/../.." && pwd)"
mkdir -p "$1"; OUT="$(cd "$1" && pwd)"
: "${QCP_COQ_FLAGS:?run under env-exec.sh}"
T=""
P="$PKG"
while [ "$P" != "/" ]; do
  if [ -x "$P/research/sol-pipeline-comparison-20261030/tools/qemu-hexagon-static" ]; then T="$P/research/sol-pipeline-comparison-20261030/tools"; break; fi
  P="$(dirname "$P")"
done
[ -n "$T" ] || { echo "tools dir not found"; exit 2; }
export ZIG_GLOBAL_CACHE_DIR="$OUT/zig-g" ZIG_LOCAL_CACHE_DIR="$OUT/zig-l"
G="$OUT/gen"; DT="$OUT/lib"
mkdir -p "$G" "$DT/HvxL" "$DT/HvxP" "$DT/LutSpec"
cp "$PKG/contracts/HvxModel.v" "$DT/HvxL/"; cp "$PKG/proof/bridge/hvx/HvxLutCore.v" "$DT/HvxP/"; cp "$PKG/proof/bridge/LutSpec.v" "$DT/LutSpec/"
FL=$(python3 -c "import json,os;print(' '.join(json.load(open(os.environ['QCP_COQ_FLAGS']))['flags'][2:]))")
QF="$FL -Q $DT/LutSpec LutSpec -Q $DT/HvxL HvxL -Q $DT/HvxP HvxP"
( cd "$DT" && coqc $QF LutSpec/LutSpec.v && coqc $QF HvxL/HvxModel.v && coqc $QF HvxP/HvxLutCore.v ) > "$OUT/libs.log" 2>&1 || { echo "library build failed"; cat "$OUT/libs.log"; exit 1; }

CFLAGS="-target hexagon-linux-musl -mcpu=hexagonv67+hvxv66+hvx_length128b -O2 -static"
R="$OUT/results.txt"
{
  echo "HVX difftest (real instruction under qemu-hexagon-static -cpu v67, 128-byte HVX) vs Coq named functions"
  echo "compiler flags: $CFLAGS"
  echo "coq: $(coqc --version 2>&1 | head -1)"
} > "$R"
$T/ziglang/zig cc $CFLAGS "$D/hvx_arch.c" -o "$G/hvx_arch.elf" > "$G/arch.cc.log" 2>&1 || { echo "arch build failed"; cat "$G/arch.cc.log"; exit 1; }
{ echo "macros under those flags:"; $T/qemu-hexagon-static -cpu v67 "$G/hvx_arch.elf"; } >> "$R"

# name:source:arg -> coverage group
TESTS="vror:hvx_vror.c: vshuff:hvx_vshuff.c: vlut32:hvx_vlut32.c:0 vlut32or:hvx_vlut32.c:1 vloadu:hvx_mem.c:0 vstore:hvx_mem.c:1 lut_vtable:hvx_block.c:0 lut_block:hvx_block.c:1"
fail=0
echo "name | cases | mismatches | qemu_rc | coqc_rc" >> "$R"
for t in $TESTS; do
  name=${t%%:*}; rest=${t#*:}; src=${rest%%:*}; arg=${rest#*:}
  $T/ziglang/zig cc $CFLAGS "$D/$src" -I "$D" -o "$G/$name.elf" > "$G/$name.cc.log" 2>&1 || { echo "build $name failed"; cat "$G/$name.cc.log"; fail=1; continue; }
  $T/qemu-hexagon-static -cpu v67 "$G/$name.elf" $arg > "$G/Dt_$name.v"; rc=$?
  ( cd "$G" && coqc -noglob $QF "Dt_$name.v" > "$G/Dt_$name.log" 2>&1 ); crc=$?
  pair=$(grep -o '([0-9]*%nat, [0-9]*%nat)' "$G/Dt_$name.log" | head -1 | tr -d '() nat%')
  cases=${pair%%,*}; mism=${pair##*,}
  echo "RESULT $name cases=${cases:-0} mismatches=${mism:-NA} qemu_rc=$rc coqc_rc=$crc" >> "$R"
  [ "$rc" = 0 ] && [ "$crc" = 0 ] && [ "${mism:-NA}" = 0 ] && [ "${cases:-0}" -gt 0 ] || fail=1
done

# negative controls: deliberately wrong Coq side must produce mismatches (harness can detect errors)
grep -v "all_ok" "$G/Dt_vror.v" | sed 's/hvx_vror vu rt/hvx_vror vu (rt + 1)/' > "$G/Neg_vror.v"
grep -v "all_ok" "$G/Dt_vlut32.v" | sed 's/hvx_vlut32 vx tb rt/hvx_vlut32 vx tb (rt + 2)/' > "$G/Neg_vlut32.v"
grep -v "all_ok" "$G/Dt_vshuff.v" | sed 's/hvx_vshuff vu vv rt/hvx_vshuff vv vu rt/g' > "$G/Neg_vshuff.v"
for name in vror vlut32 vshuff; do
  ( cd "$G" && coqc -noglob $QF "Neg_$name.v" > "$G/Neg_$name.log" 2>&1 ); crc=$?
  pair=$(grep -o '([0-9]*%nat, [0-9]*%nat)' "$G/Neg_$name.log" | head -1 | tr -d '() nat%')
  mism=${pair##*,}
  echo "NEGATIVE $name mismatches=${mism:-NA} coqc_rc=$crc" >> "$R"
  [ "$crc" = 0 ] && [ -n "$mism" ] && [ "$mism" -gt 0 ] || fail=1
done
echo "done fail=$fail" >> "$R"
cat "$R"
exit $fail
