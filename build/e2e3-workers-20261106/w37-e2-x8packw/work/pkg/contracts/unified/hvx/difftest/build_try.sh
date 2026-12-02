#!/bin/bash
# quick manual build of hvx_dt.c (the check script does the same with its own cache dirs)
cd "$(dirname "$0")"
. ../../../tools/env.sh
XNN=$L/benchmark/XNNPACK
mkdir -p $W/logs/hvx-scratch
$ZIG cc -target hexagon-linux-musl -mcpu=hexagonv67+hvxv68+hvx_length128b -O1 -static -I $XNN -I $XNN/src -I $L/tools/rvv_ptr_lower/stub-include hvx_dt.c -o $W/logs/hvx-scratch/hvx_dt_try 2>&1 | head -30
echo "ARCH" > $W/logs/hvx-scratch/try_cases.txt
$QH72 -cpu v67 $W/logs/hvx-scratch/hvx_dt_try $W/logs/hvx-scratch/try_cases.txt
