#!/bin/bash
# Differential test: x86 source (native) vs HVX target (qemu-hexagon: v67 with qemu 7.2, v73 with qemu 11.1.3, 128-byte vectors).
# usage: run_diff.sh <out dir (must not exist)>   (harness argument 2328, seed 17; the harness reports 4356 cases per run)
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
WORK=$(cd "$HERE/.." && pwd)
OUT=$1; N=2328; SEED=17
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
# --- HVX target, hexagon v67 / HVX v68 compiler flags, qemu 7.2
"$T/ziglang/zig" cc -target hexagon-linux-musl -mcpu=hexagonv67+hvxv68+hvx_length128b -O2 -static $INC -DKERNEL=xnn_x8_packw_gemm_goi_ukernel_x8c8__hvx "$HERE/harness.c" "$WORK/impl/x8-packw-x8c8-gemm-goi-hvx.c" -o "$OUT/hvx67" 2>"$OUT/hvx67.build" || { echo "hvx67 build failed"; grep -v "argument unused" "$OUT/hvx67.build" | head -30; exit 1; }
timeout 3000 "$T/qemu-hexagon-static" -cpu v67 "$OUT/hvx67" "$N" "$SEED" >"$OUT/hvx67.txt" 2>"$OUT/hvx67.err"; r=$?
cmp -s "$OUT/x86.txt" "$OUT/hvx67.txt" && c=identical || c=DIFFERENT
echo "hvx v67 rc=$r $(tail -1 "$OUT/hvx67.err") vs-x86=$c"; rc=$((rc|r)); [ $c = identical ] || rc=1
# --- HVX target, hexagon v73 / HVX v73 compiler flags, qemu 11.1.3
"$T/ziglang/zig" cc -target hexagon-linux-musl -mcpu=hexagonv73+hvxv73+hvx_length128b -O2 -static $INC -DKERNEL=xnn_x8_packw_gemm_goi_ukernel_x8c8__hvx "$HERE/harness.c" "$WORK/impl/x8-packw-x8c8-gemm-goi-hvx.c" -o "$OUT/hvx73" 2>"$OUT/hvx73.build" || { echo "hvx73 build failed"; grep -v "argument unused" "$OUT/hvx73.build" | head -30; exit 1; }
timeout 3000 "$T/qemu-11.1.3-dl/x/usr/bin/qemu-hexagon" -cpu v73 "$OUT/hvx73" "$N" "$SEED" >"$OUT/hvx73.txt" 2>"$OUT/hvx73.err"; r=$?
cmp -s "$OUT/x86.txt" "$OUT/hvx73.txt" && c=identical || c=DIFFERENT
echo "hvx v73 rc=$r $(tail -1 "$OUT/hvx73.err") vs-x86=$c"; rc=$((rc|r)); [ $c = identical ] || rc=1
echo "overall rc=$rc"; exit $rc
