#!/bin/bash
# Builds the differential binaries into difftest/bin/. Kernels are compiled straight from impl/ (unmodified).
set -e
cd "$(dirname "$0")/.."
ROOT=/srv/home/yuechunsun/tools/lean
X=$ROOT/benchmark/XNNPACK
T=$ROOT/research/sol-pipeline-comparison-20261030/tools
INC="-I$X -I$X/include -I$ROOT/tools/rvv_ptr_lower/stub-include"
mkdir -p difftest/bin
# host: AVX2 kernel (several opt levels), real init for the parameter generator
gcc -O2 $INC -c $X/src/microparams-init.c -o difftest/bin/mpi.o
gcc -O2 $INC difftest/gen_params.c difftest/bin/mpi.o -lm -o difftest/bin/gen_params
for O in O0 O2 O3; do
  gcc -$O -mavx2 $INC -c impl/qs8-vadd-minmax-avx2-mul32-ld64-u16.c -o difftest/bin/avx2_$O.o
  gcc -O2 $INC -DUK=xnn_qs8_vadd_minmax_ukernel__avx2_mul32_ld64_u16 -c difftest/dt.c -o difftest/bin/dt_avx2_$O.o
  gcc difftest/bin/dt_avx2_$O.o difftest/bin/avx2_$O.o -o difftest/bin/dt_avx2_$O
done
# NEON: zig cc aarch64, run under qemu-aarch64
for O in O0 O2; do
  $T/ziglang/zig cc -target aarch64-linux-musl -$O $INC -DUK=xnn_qs8_vadd_minmax_ukernel__neon_ld64_u32 \
    -static difftest/dt.c impl/qs8-vadd-minmax-neon-ld64-u32.c -o difftest/bin/dt_neon_$O
done
ls -l difftest/bin
