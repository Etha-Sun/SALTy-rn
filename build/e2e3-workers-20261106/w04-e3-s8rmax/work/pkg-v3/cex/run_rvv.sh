#!/usr/bin/env bash
# Build original impl/s8-rmax-rvv-u8v.c for rv64gcv and run under QEMU at several VLEN.
set -u
TA1S=${3:-false}
HERE=$(cd "$(dirname "$0")/.." && pwd)
ROOT=/srv/home/yuechunsun/tools/lean
X=$ROOT/benchmark/XNNPACK
T=$ROOT/research/sol-pipeline-comparison-20261030/tools
SRC=${1:-$HERE/impl/s8-rmax-rvv-u8v.c}
OUT=${2:-$HERE/cex/rvv_original}
$T/ziglang/zig cc -target riscv64-linux-musl -mcpu=baseline_rv64+v -O2 -static \
  -I "$HERE/cex/stubs" "$SRC" "$HERE/cex/harness_rvv.c" -o "$OUT" || exit 2
for vlen in 128 256 512; do
  vlmax=$((vlen))   # e8m8: VLMAX = VLEN/8*8 = VLEN
  echo "== VLEN=$vlen (e8m8 VLMAX=$vlmax)"
  for spec in "$((vlmax+1)) -128 -128" "$((vlmax+1)) -5 -128" "$((2*vlmax+3)) -128 -128" "$((2*vlmax)) -128 -128" "$vlmax -128 -128" "7 -128 -128"; do
    $T/qemu-riscv64-static -cpu rv64,v=true,vlen=$vlen,vext_spec=v1.0,rvv_ta_all_1s=$TA1S,rvv_ma_all_1s=$TA1S "$OUT" $spec
  done
done
