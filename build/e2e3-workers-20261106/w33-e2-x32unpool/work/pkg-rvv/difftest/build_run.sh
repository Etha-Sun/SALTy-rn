#!/usr/bin/env bash
# usage: build_run.sh <rvv|hvx-skip> <out-dir> <ncases> <seed> [<seed> ...]   (only rvv is implemented in this file)
# Builds and runs, on the same cases: x86 sse2 source (native), x86 scalar (native), riscv scalar (qemu vlen128), riscv rvv target
# (qemu vlen 128/256/512, tail/mask agnostic = undisturbed and all-1s). Records every compile command in <out-dir>/commands.txt.
set -u
W=$(cd "$(dirname "$0")/.." && pwd)
R=${VEKTO_REPO:?VEKTO_REPO (repository root with benchmark/XNNPACK, zig and qemu) must be set}
X=$R/benchmark/XNNPACK
T=$R/research/sol-pipeline-comparison-20261030/tools
ZC=$(mktemp -d)
export ZIG_GLOBAL_CACHE_DIR=$ZC/g
export ZIG_LOCAL_CACHE_DIR=$ZC/l
MODE=$1; OUT=$2; NC=$3; shift 3
SEEDS="$*"
mkdir -p "$OUT"; : > "$OUT/commands.txt"
INC="-I $X -I $X/src -I $W/tools/rvv_ptr_lower/stub-include"
b() { echo "$*" >> "$OUT/commands.txt"; "$@"; }
b gcc -O2 -msse2 $INC -DKERNEL=xnn_x32_unpool_ukernel__sse2 "$W/impl/x32-unpool-sse2.c" "$W/difftest/harness.c" -o "$OUT/x86_sse2" || exit 2
b gcc -O2 -msse2 $INC -DKERNEL=xnn_x32_unpool_ukernel__scalar "$W/impl/x32-unpool-scalar.c" "$W/difftest/harness.c" -o "$OUT/x86_scalar" || exit 2
RV="$T/ziglang/zig cc -target riscv64-linux-musl -mcpu=baseline_rv64+v -O2 -static"
b $RV $INC -DKERNEL=xnn_x32_unpool_ukernel__scalar "$W/impl/x32-unpool-scalar.c" "$W/difftest/harness.c" -o "$OUT/rv_scalar" || exit 2
b $RV $INC -DKERNEL=xnn_x32_unpool_ukernel__rvv "$W/impl/x32-unpool-rvv.c" "$W/difftest/harness.c" -o "$OUT/rv_rvv" || exit 2
rc=0
for seed in $SEEDS; do
  $OUT/x86_sse2 $seed $NC > $OUT/s$seed.x86_sse2.txt
  $OUT/x86_scalar $seed $NC > $OUT/s$seed.x86_scalar.txt
  $T/qemu-riscv64-static -cpu rv64,v=true,vlen=128,vext_spec=v1.0 $OUT/rv_scalar $seed $NC > $OUT/s$seed.rv_scalar.txt
  for ta in false true; do for vlen in 128 256 512; do
    $T/qemu-riscv64-static -cpu rv64,v=true,vlen=$vlen,vext_spec=v1.0,rvv_ta_all_1s=$ta,rvv_ma_all_1s=$ta $OUT/rv_rvv $seed $NC > $OUT/s$seed.rv_rvv.vlen$vlen.ta$ta.txt || { echo "RUN FAIL rvv vlen=$vlen ta=$ta seed=$seed"; rc=1; }
  done; done
  ref=$OUT/s$seed.x86_sse2.txt
  for f in $ref $OUT/s$seed.x86_scalar.txt $OUT/s$seed.rv_scalar.txt $OUT/s$seed.rv_rvv.*.txt; do
    if cmp -s $ref $f; then same=yes; else same=NO; fi
    bad=$(grep -c "BAD" $f)
    echo "seed=$seed $(basename $f): cases=$(wc -l < $f) identical-to-x86_sse2=$same BAD-flags=$bad"
    if [ "$same" != yes ] || [ "$bad" != 0 ]; then rc=1; fi
  done
done
echo "difftest rc=$rc"
exit $rc
