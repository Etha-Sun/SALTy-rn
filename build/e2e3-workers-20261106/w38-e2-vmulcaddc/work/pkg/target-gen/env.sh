#!/bin/bash
# common environment for target generation / differential tests
# (pinned external tools: zig, qemu, XNNPACK 867d5a34 in the repository; the stub include dir is the one vendored in this package)
T=/srv/home/yuechunsun/tools/lean/research/sol-pipeline-comparison-20261030/tools
X=${VEKTO_XNNPACK:-/srv/home/yuechunsun/tools/lean/benchmark/XNNPACK}
TOOLS="$(cd "$(dirname "${BASH_SOURCE[0]}")/../proof/vendor/rvv_ptr_lower" && pwd)"
ZIG=$T/ziglang/zig
QRV=$T/qemu-riscv64-static
QRV11=$T/qemu-11.1.3-dl/x/usr/bin/qemu-riscv64
export ZIG_GLOBAL_CACHE_DIR=${TMPDIR:-/tmp}/zc38
export ZIG_LOCAL_CACHE_DIR=${TMPDIR:-/tmp}/zc38
mkdir -p $ZIG_GLOBAL_CACHE_DIR
