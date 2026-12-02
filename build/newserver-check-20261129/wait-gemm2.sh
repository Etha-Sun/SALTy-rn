#!/usr/bin/env bash
W=/srv/home/yuechunsun/tools/lean/build/e1-codex-20261111/c03-gemm-igemm/work
end=$((SECONDS+21600))
while [ $SECONDS -lt $end ]; do
  a=$(systemctl --user is-active e1sup-c03-gemm-msg46-256); b=$(systemctl --user is-active e1sup-c03-gemm-msg46-512)
  [ "$a" != active ] && [ "$b" != active ] && { cat $W/runs/msg46-supervisor256-full01.rc $W/runs/msg46-supervisor512-full01.rc 2>&1; exit 0; }
  sleep 300; done; echo "still running after 6h"
