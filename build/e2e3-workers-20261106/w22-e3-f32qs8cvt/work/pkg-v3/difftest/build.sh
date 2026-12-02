#!/usr/bin/env bash
# Build original impl/ kernels (unmodified) with the harness: NEON (aarch64) and RVV (rv64gcv).
set -eu
HERE=$(cd "$(dirname "$0")/.." && pwd)
ROOT=/srv/home/yuechunsun/tools/lean
X=$ROOT/benchmark/XNNPACK
Z=$ROOT/research/sol-pipeline-comparison-20261030/tools/ziglang/zig
cd "$HERE"
export ZIG_GLOBAL_CACHE_DIR=$HERE/zigcache ZIG_LOCAL_CACHE_DIR=$HERE/zigcache
mkdir -p $HERE/zigcache difftest/bin
for O in O0 O2; do
  $Z cc -target aarch64-linux-musl -$O -ffp-contract=off -static -I $X -I $X/include -I $ROOT/tools/rvv_ptr_lower/stub-include \
    -DKERNEL=xnn_f32_qs8_vcvt_ukernel__neonv8_u32 \
    impl/src/f32-qs8-vcvt/gen/f32-qs8-vcvt-neonv8-u32.c difftest/dt.c -o difftest/bin/neon_$O -lm
  $Z cc -target riscv64-linux-musl -mcpu=baseline_rv64+v -$O -ffp-contract=off -static -I $X -I $X/include -I $ROOT/tools/rvv_ptr_lower/stub-include \
    -DKERNEL=xnn_f32_qs8_vcvt_ukernel__rvv_u2v \
    impl/src/f32-qs8-vcvt/gen/f32-qs8-vcvt-rvv-u2v.c difftest/dt.c -o difftest/bin/rvv_$O -lm
done
echo built
