#!/bin/bash
# usage: run_chk.sh <rundir-name> [extra check.py args...]
W=/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w16-e3-qs8f32cvt/work
cd $W
R=$W/dev/$1
shift
rm -rf $R
mkdir -p $R
timeout 21600 python3 proof/check.py --jobs 32 --run-dir $R "$@" > $W/logs/$(basename $R).out 2>&1
echo "rc=$?" >> $W/logs/$(basename $R).out
