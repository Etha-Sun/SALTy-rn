#!/bin/bash
# common environment for target generation / differential tests
W=/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w10-e2-f32vsigmoid/work
T=/srv/home/yuechunsun/tools/lean/research/sol-pipeline-comparison-20261030/tools
X=/srv/home/yuechunsun/tools/lean/benchmark/XNNPACK
ZIG=$T/ziglang/zig
QRV=$T/qemu-riscv64-static
QRV11=$T/qemu-11.1.3-dl/x/usr/bin/qemu-riscv64
export ZIG_GLOBAL_CACHE_DIR=$W/zigcache
export ZIG_LOCAL_CACHE_DIR=$W/zigcache
mkdir -p $W/zigcache
