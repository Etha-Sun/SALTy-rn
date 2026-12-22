#!/bin/bash
# usage: build_run.sh <outdir> [ncases_random]
# Builds neon_dt.c at -O0 and -O2 (zig cc = clang 20.1.2, aarch64, -ffp-contract=off) and runs both under qemu-aarch64.
# The harness checks FPCR (printed as the first line) -- check.py asserts it is 0.
set -e
D=$(cd "$(dirname "$0")" && pwd)
OUT=$1
NR=${2:-700}
export ZIG_GLOBAL_CACHE_DIR=${ZIG_GLOBAL_CACHE_DIR:-$OUT/zig-cache}
T=/srv/home/yuechunsun/tools/lean/research/sol-pipeline-comparison-20261030/tools
mkdir -p "$OUT"
for O in O0 O2; do
  $T/ziglang/zig cc -target aarch64-linux-musl -$O -static -ffp-contract=off "$D/neon_dt.c" -o "$OUT/neon_dt_$O" 2> "$OUT/build_$O.log" || { cat "$OUT/build_$O.log"; exit 1; }
done
task_pids=()
for O in O0 O2; do
  $T/qemu-aarch64-static "$OUT/neon_dt_$O" $NR > "$OUT/dt_$O.out" &
  task_pids+=("$!")
done
for task_pid in "${task_pids[@]}"; do wait "$task_pid"; done
wc -l "$OUT/dt_O0.out" "$OUT/dt_O2.out"
