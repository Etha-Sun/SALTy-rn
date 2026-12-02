#!/usr/bin/env bash
# usage: build_run.sh <out-dir> <ncases> <seed> [<seed> ...]
# Builds and runs, on the same cases: x86 sse2 source (native), x86 scalar (native), hexagon scalar (qemu-hexagon 7.2, v67), hexagon HVX target
# (qemu-hexagon 7.2 v67 and qemu 11.1.3 v73; 128-byte vectors).  Every compile command is written to <out-dir>/commands.txt.
set -u
W=$(cd "$(dirname "$0")/.." && pwd)
R=${VEKTO_REPO:?VEKTO_REPO (repository root with benchmark/XNNPACK, zig and qemu) must be set}
X=$R/benchmark/XNNPACK
T=$R/research/sol-pipeline-comparison-20261030/tools
ZC=$(mktemp -d)
export ZIG_GLOBAL_CACHE_DIR=$ZC/g
export ZIG_LOCAL_CACHE_DIR=$ZC/l
OUT=$1; NC=$2; shift 2
SEEDS="$*"
mkdir -p "$OUT"; : > "$OUT/commands.txt"
INC="-I $X -I $X/src -I $W/tools/rvv_ptr_lower/stub-include"
b() { echo "$*" >> "$OUT/commands.txt"; "$@"; }
b gcc -O2 -msse2 $INC -DKERNEL=xnn_x32_unpool_ukernel__sse2 "$W/impl/x32-unpool-sse2.c" "$W/difftest/harness.c" -o "$OUT/x86_sse2" || exit 2
b gcc -O2 -msse2 $INC -DKERNEL=xnn_x32_unpool_ukernel__scalar "$W/impl/x32-unpool-scalar.c" "$W/difftest/harness.c" -o "$OUT/x86_scalar" || exit 2
HX="$T/ziglang/zig cc -target hexagon-linux-musl -mcpu=hexagonv67+hvxv68+hvx_length128b -O1 -static"
b $HX $INC -DKERNEL=xnn_x32_unpool_ukernel__scalar "$W/impl/x32-unpool-scalar.c" "$W/difftest/harness.c" -o "$OUT/hx_scalar" || exit 2
b $HX $INC -DKERNEL=xnn_x32_unpool_ukernel__hvx "$W/impl/x32-unpool-hvx.c" "$W/difftest/harness.c" -o "$OUT/hx_hvx" || exit 2
rc=0
for seed in $SEEDS; do
  $OUT/x86_sse2 $seed $NC > $OUT/s$seed.x86_sse2.txt
  $OUT/x86_scalar $seed $NC > $OUT/s$seed.x86_scalar.txt
  $T/qemu-hexagon-static -cpu v67 $OUT/hx_scalar $seed $NC > $OUT/s$seed.hx_scalar.txt
  $T/qemu-hexagon-static -cpu v67 $OUT/hx_hvx $seed $NC > $OUT/s$seed.hx_hvx.v67.txt || { echo "RUN FAIL hvx v67 seed=$seed"; rc=1; }
  $T/qemu-11.1.3-dl/x/usr/bin/qemu-hexagon -cpu v73 $OUT/hx_hvx $seed $NC > $OUT/s$seed.hx_hvx.v73.txt || { echo "RUN FAIL hvx v73 seed=$seed"; rc=1; }
  ref=$OUT/s$seed.x86_sse2.txt
  for f in $ref $OUT/s$seed.x86_scalar.txt $OUT/s$seed.hx_scalar.txt $OUT/s$seed.hx_hvx.v67.txt $OUT/s$seed.hx_hvx.v73.txt; do
    if cmp -s $ref $f; then same=yes; else same=NO; fi
    bad=$(grep -c "BAD" $f)
    echo "seed=$seed $(basename $f): cases=$(wc -l < $f) identical-to-x86_sse2=$same BAD-flags=$bad"
    if [ "$same" != yes ] || [ "$bad" != 0 ]; then rc=1; fi
  done
done
echo "difftest rc=$rc"
exit $rc
