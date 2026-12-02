#!/usr/bin/env bash
# usage: dev/waitrc.sh <run-number> <kernel>...  prints one line per package when its log has an rc= line
cd /srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w17-e3-rminmax-family/work/pkg-v3
n="$1"
shift
for k in "$@"; do
  (
    until grep -q '^rc=' "logs/check-$k-$n.log" 2>/dev/null; do sleep 20; done
    echo "$k $(grep '^rc=' logs/check-$k-$n.log) $(grep -m1 -E 'Error|assert' logs/check-$k-$n.log | cut -c1-200)"
  ) &
done
wait
