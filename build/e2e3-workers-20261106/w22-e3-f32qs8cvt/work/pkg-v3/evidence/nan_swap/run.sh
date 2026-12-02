#!/usr/bin/env bash
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
T=/srv/home/yuechunsun/tools/lean/research/sol-pipeline-comparison-20261030/tools
export ZIG_GLOBAL_CACHE_DIR=$HERE/zc ZIG_LOCAL_CACHE_DIR=$HERE/zc
$T/ziglang/zig cc -target riscv64-linux-musl -mcpu=baseline_rv64+v -O1 -static $HERE/t.c -o $HERE/t
$T/qemu-riscv64-static -cpu rv64,v=true,vlen=128,vext_spec=v1.0 $HERE/t
