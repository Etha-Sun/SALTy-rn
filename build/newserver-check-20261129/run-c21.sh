#!/usr/bin/env bash
D=/srv/home/yuechunsun/tools/lean/build/newserver-check-20261129
cd $D/c21/pkg && timeout 14400 /srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh python3 proof/check.py --jobs 32 --run-dir $D/c21/run > $D/c21.log 2>&1; echo "c21 rc=$?" > $D/c21.rc
