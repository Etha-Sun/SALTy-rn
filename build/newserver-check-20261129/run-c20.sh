#!/usr/bin/env bash
D=/srv/home/yuechunsun/tools/lean/build/newserver-check-20261129
cd $D/c20/pkg && timeout 14400 /srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh python3 proof/check.py --jobs 32 --run-dir $D/c20/run > $D/c20.log 2>&1; echo "c20 rc=$?" > $D/c20.rc
