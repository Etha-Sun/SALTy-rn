#!/usr/bin/env bash
# usage: run.sh <target-c-file> <out-dir> <ncases> <seed> [<seed> ...]
# Builds: x86 sse_u8 (native), x86/riscv scalar_u2 (-ffp-contract=off), riscv rvv target; runs and compares
# canonical-NaN output hashes (outputs, guard cells and gap cells; every non-NaN lane compared bit-exactly).
set -u
W=$(cd "$(dirname "$0")/.." && pwd)
R=/srv/home/yuechunsun/tools/lean
X=$R/benchmark/XNNPACK
T=$R/research/sol-pipeline-comparison-20261030/tools
TARGET=$1; OUT=$2; NC=$3; shift 3
SEEDS="$*"
mkdir -p "$OUT"
INC="-I $X -I $X/src -I $R/tools/rvv_ptr_lower/stub-include"
build_x86() {
  gcc -O2 -ffp-contract=off -msse2 -mno-fma -mno-avx $INC -DKERNEL=$3 "$2" "$W/difftest/harness.c" -o "$OUT/$1" 2>"$OUT/$1.build.log" || { echo "BUILD FAIL $1"; cat "$OUT/$1.build.log"; exit 2; }
}
build_rv() {
  $T/ziglang/zig cc -target riscv64-linux-musl -mcpu=baseline_rv64+v+zvfh -O2 -ffp-contract=off -static $INC -DKERNEL=$3 "$2" "$W/difftest/harness.c" -o "$OUT/$1" 2>"$OUT/$1.build.log" || { echo "BUILD FAIL $1"; cat "$OUT/$1.build.log"; exit 2; }
}
build_x86 x86_sse_u8 $W/impl/f32-ibilinear-sse-u8.c xnn_f32_ibilinear_ukernel__sse_u8
build_x86 x86_scalar_u2 $W/impl/f32-ibilinear-scalar-u2.c xnn_f32_ibilinear_ukernel__scalar_u2
build_rv rv_scalar_u2 $W/impl/f32-ibilinear-scalar-u2.c xnn_f32_ibilinear_ukernel__scalar_u2
SYM=$(grep -o 'xnn_f32_ibilinear_ukernel__[a-z0-9_]*' "$TARGET" | head -1)
build_rv rv_target "$TARGET" $SYM
rc=0
for seed in $SEEDS; do
  $OUT/x86_sse_u8 $seed $NC > $OUT/s$seed.x86_sse_u8.txt
  $OUT/x86_scalar_u2 $seed $NC > $OUT/s$seed.x86_scalar_u2.txt
  $T/qemu-riscv64-static -cpu rv64,v=true,vlen=128,vext_spec=v1.0 $OUT/rv_scalar_u2 $seed $NC > $OUT/s$seed.rv_scalar_u2.txt
  for ta in false true; do
    for vlen in 128 256 512; do
      $T/qemu-riscv64-static -cpu rv64,v=true,vlen=$vlen,vext_spec=v1.0,rvv_ta_all_1s=$ta,rvv_ma_all_1s=$ta $OUT/rv_target $seed $NC > $OUT/s$seed.rv_target.vlen$vlen.ta$ta.txt || { echo "RUN FAIL rv_target vlen=$vlen ta=$ta seed=$seed"; rc=1; }
    done
  done
  ref=$OUT/s$seed.x86_sse_u8.txt
  for f in $OUT/s$seed.x86_scalar_u2.txt $OUT/s$seed.rv_scalar_u2.txt $OUT/s$seed.rv_target.*.txt; do
    n=$(awk 'NR==FNR{a[$2]=$9;next} {if(a[$2]!=$9) c++} END{print c+0}' $ref $f)
    t=$(wc -l < $f)
    echo "seed=$seed $(basename $f): cases=$t canon-mismatch-vs-x86_sse_u8=$n"
    if [ "$n" != 0 ]; then rc=1; fi
    if [ "$t" != "$NC" ]; then rc=1; fi
  done
done
exit $rc
