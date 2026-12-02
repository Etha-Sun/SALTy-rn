#!/usr/bin/env bash
# Development helper: create the f32-vabs-avx-v2 skeleton from the probe tree (not part of the package).
set -euo pipefail
W=/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w02-avx-probe/work
cd $W
P=f32-vabs-avx-v2
mkdir -p $P/impl $P/shim $P/spec $P/proof/bridge $P/proof/annotations $P/proof/c/AvxShim $P/proof/coq/AvxShim $P/proof/gen $P/proof/lowered $P/proof/witness
rm -rf $P/impl/src $P/shim/include
cp -r vabs-avx/impl/src $P/impl/src
cp -r vabs-avx/shim/include $P/shim/include
cp vabs-avx/shim/gen_immintrin.py $P/shim/
cp vabs-avx/proof/c/AvxShim/avx_array.strategies $P/proof/c/AvxShim/
sha256sum $P/impl/src/f32-vunary/gen/f32-vabs-avx.c $P/impl/src/xnnpack/simd/f32-avx-base.h $P/impl/src/xnnpack/simd/f32-avx.h
X=/srv/home/yuechunsun/tools/lean/benchmark/XNNPACK
sha256sum $X/src/f32-vunary/gen/f32-vabs-avx.c $X/src/xnnpack/simd/f32-avx-base.h $X/src/xnnpack/simd/f32-avx.h
(cd $X && git rev-parse HEAD)
