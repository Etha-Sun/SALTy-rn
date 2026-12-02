#!/bin/bash
# usage: build_rvv.sh <kernel.c> <driver.c> <out>
set -e
. "$(dirname "$0")/env.sh"
K=$1; D=$2; O=$3
$ZIG cc -target riscv64-linux-musl -mcpu=baseline_rv64+v -O2 -ffp-contract=off -static \
  -I$X -I$X/include "$K" "$D" -o "$O"
