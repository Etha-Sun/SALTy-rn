#!/usr/bin/env bash
W=/srv/home/yuechunsun/tools/lean/build/e1-codex-20261111/c03-gemm-igemm/work
end=$((SECONDS+21600))
while [ $SECONDS -lt $end ]; do [ -f $W/runs/msg46-supervisor128-full01.rc ] && { cat $W/runs/msg46-supervisor128-full01.rc; exit 0; }; systemctl --user is-active -q e1sup-c03-gemm-msg46-128 || { echo "unit ended without rc"; exit 0; }; sleep 300; done; echo "still running after 6h"
