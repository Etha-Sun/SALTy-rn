#!/usr/bin/env bash
# usage: dev/gonu.sh <run-number> <flag-or-empty> <kernel>...   runs go.sh for the given packages in parallel
W=/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w17-e3-rminmax-family/work/pkg-v3
cd "$W"
n="$1"
flag="$2"
shift 2
for k in "$@"; do
  bash dev/go.sh "$k" "$n" "$flag" &
done
wait
