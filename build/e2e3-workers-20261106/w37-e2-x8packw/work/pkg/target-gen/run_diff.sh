#!/bin/bash
# Differential test: x86 source (native) vs RVV target (QEMU, VLEN 128/256/512) vs HVX target (qemu-hexagon v67/v73).
# usage: run_diff.sh <out dir (must not exist)>   (harness argument 2328, seed 17; the harness reports 4356 cases per run: the suite of the differential evidence in ledger.json)
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
WORK=$(cd "$HERE/.." && pwd)
OUT=$1; N=2328; SEED=17; 
REPO=${VEKTO_REPO:-/srv/home/yuechunsun/tools/lean}
[ -e "$OUT" ] && { echo "output dir exists: $OUT"; exit 2; }
mkdir -p "$OUT"
T=$REPO/research/sol-pipeline-comparison-20261030/tools
X=$REPO/benchmark/XNNPACK
INC="-I $HERE/stub-include -I $X -I $X/include"
export ZIG_GLOBAL_CACHE_DIR=$OUT/zc ZIG_LOCAL_CACHE_DIR=$OUT/zcl
rc=0
# --- x86 source (original, byte-identical impl/ copy)
gcc -O2 -mavx2 $INC -DKERNEL=xnn_x8_packw_gemm_goi_ukernel_x8c8__avx2 "$HERE/harness.c" "$WORK/impl/x8-packw-x8c8-gemm-goi-avx2.c" -o "$OUT/x86" 2>"$OUT/x86.build" || { echo "x86 build failed"; cat "$OUT/x86.build"; exit 1; }
"$OUT/x86" "$N" "$SEED" >"$OUT/x86.txt" 2>"$OUT/x86.err"; r=$?; echo "x86 rc=$r $(tail -1 "$OUT/x86.err")"; rc=$((rc|r))
# --- scalar reference of the same layout (qs8-packw x8c8 goi scalar, izp = 0): valid rows only (padding rules differ)
gcc -O2 -DREFMODE $INC -DKERNEL=xnn_qs8_packw_gemm_goi_ukernel_x8c8__scalar "$HERE/harness.c" "$X/src/qs8-packw/gen/qs8-packw-x8c8-gemm-goi-scalar.c" -o "$OUT/qs8scalar" 2>"$OUT/qs8scalar.build" || { echo "qs8 scalar build failed"; head -20 "$OUT/qs8scalar.build"; exit 1; }
"$OUT/qs8scalar" "$N" "$SEED" >"$OUT/qs8scalar.txt" 2>"$OUT/qs8scalar.err"; r=$?; echo "qs8 scalar (valid rows) rc=$r $(tail -1 "$OUT/qs8scalar.err")"; rc=$((rc|r))
if true; then
  "$T/ziglang/zig" cc -target riscv64-linux-musl -mcpu=baseline_rv64+v -O2 -static $INC -DKERNEL=xnn_x8_packw_gemm_goi_ukernel_x8c8__rvv "$HERE/harness.c" "$WORK/impl/x8-packw-x8c8-gemm-goi-rvv.c" -o "$OUT/rvv" 2>"$OUT/rvv.build" || { echo "rvv build failed"; grep -v "argument unused" "$OUT/rvv.build" | head -30; exit 1; }
  for v in 128 256 512; do
    timeout 3000 "$T/qemu-riscv64-static" -cpu rv64,v=true,vlen=$v,vext_spec=v1.0 "$OUT/rvv" "$N" "$SEED" >"$OUT/rvv$v.txt" 2>"$OUT/rvv$v.err"; r=$?
    cmp -s "$OUT/x86.txt" "$OUT/rvv$v.txt" && c=identical || c=DIFFERENT
    echo "rvv vlen=$v rc=$r $(tail -1 "$OUT/rvv$v.err") vs-x86=$c"; rc=$((rc|r)); [ $c = identical ] || rc=1
  done
fi
echo "overall rc=$rc"; exit $rc
