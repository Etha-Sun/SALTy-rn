#!/bin/bash
# Build the differential harness for the AVX2 kernel (native, gcc and clang) and NEON kernel (zig clang, aarch64).
set -e
export ZIG_GLOBAL_CACHE_DIR=/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w16-e3-qs8f32cvt/work/zigcache ZIG_LOCAL_CACHE_DIR=/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w16-e3-qs8f32cvt/work/zigcache
W=/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w16-e3-qs8f32cvt/work
X=/srv/home/yuechunsun/tools/lean/benchmark/XNNPACK
T=/srv/home/yuechunsun/tools/lean/research/sol-pipeline-comparison-20261030/tools
OUT=${1:-$W/difftest/bin}
mkdir -p "$OUT"
cd "$W/difftest"
for opt in O0 O2; do
  gcc -$opt -mavx2 -ffp-contract=off -I"$X" -I"$X/include" -I/srv/home/yuechunsun/tools/lean/tools/rvv_ptr_lower/stub-include -DKERNEL_FILE="$W/impl/src/qs8-f32-vcvt/gen/qs8-f32-vcvt-avx2-u16.c" \
      -DKERNEL_FN=xnn_qs8_f32_vcvt_ukernel__avx2_u16 dt.c -o "$OUT/avx2_gcc_$opt"
  clang -$opt -mavx2 -ffp-contract=off -I"$X" -I"$X/include" -I/srv/home/yuechunsun/tools/lean/tools/rvv_ptr_lower/stub-include -DKERNEL_FILE="$W/impl/src/qs8-f32-vcvt/gen/qs8-f32-vcvt-avx2-u16.c" \
      -DKERNEL_FN=xnn_qs8_f32_vcvt_ukernel__avx2_u16 dt.c -o "$OUT/avx2_clang_$opt"
  "$T/ziglang/zig" cc -target aarch64-linux-musl -$opt -ffp-contract=off -static -I"$X" -I"$X/include" -I/srv/home/yuechunsun/tools/lean/tools/rvv_ptr_lower/stub-include -DKERNEL_FILE="$W/impl/src/qs8-f32-vcvt/gen/qs8-f32-vcvt-neon-u32.c" \
      -DKERNEL_FN=xnn_qs8_f32_vcvt_ukernel__neon_u32 dt.c -o "$OUT/neon_zig_$opt"
done
ls -la "$OUT"
