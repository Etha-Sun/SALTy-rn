#\!/usr/bin/env bash
# Run the package gate from an empty run directory: run_check.sh <name>
set -uo pipefail
W=/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w02-avx-probe/work
cd $W/f32-vabs-avx-v2
rm -rf $W/runs/$1
python3 proof/check.py --jobs 32 --run-dir $W/runs/$1 > $W/logs/check_$1.log 2>&1
echo "rc=$?" >> $W/logs/check_$1.log
