#!/usr/bin/env bash
# Negative control (not a gate of the target itself): each mutant of the HVX target must be detected (output differs from the x86 sse2 output, or a BAD flag, or a fault).
set -u
W=$(cd "$(dirname "$0")/.." && pwd)
R=${VEKTO_REPO:?VEKTO_REPO (repository root with benchmark/XNNPACK, zig and qemu) must be set}
X=$R/benchmark/XNNPACK
T=$R/research/sol-pipeline-comparison-20261030/tools
ZC=$(mktemp -d)
export ZIG_GLOBAL_CACHE_DIR=$ZC/g
export ZIG_LOCAL_CACHE_DIR=$ZC/l
OUT=$1; NC=$2
mkdir -p "$OUT"
INC="-I $X -I $X/src -I $W/tools/rvv_ptr_lower/stub-include"
gcc -O2 -msse2 $INC -DKERNEL=xnn_x32_unpool_ukernel__sse2 "$W/impl/x32-unpool-sse2.c" "$W/difftest/harness.c" -o "$OUT/x86_sse2" || exit 2
$OUT/x86_sse2 7 $NC > "$OUT/ref.txt"
rc=0
for m in "$W"/difftest/mutants/hvx-m*.c; do
  n=$(basename "$m" .c)
  $T/ziglang/zig cc -target hexagon-linux-musl -mcpu=hexagonv67+hvxv68+hvx_length128b -O1 -static $INC -DKERNEL=xnn_x32_unpool_ukernel__hvx "$m" "$W/difftest/harness.c" -o "$OUT/$n" || exit 2
  $T/qemu-hexagon-static -cpu v67 "$OUT/$n" 7 $NC > "$OUT/$n.txt" 2> "$OUT/$n.err"
  if cmp -s "$OUT/ref.txt" "$OUT/$n.txt" && ! grep -q BAD "$OUT/$n.txt"; then echo "$n: NOT DETECTED"; rc=1; else echo "$n: detected (exit=$(wc -l < $OUT/$n.txt) lines, BAD=$(grep -c BAD $OUT/$n.txt))"; fi
done
exit $rc
