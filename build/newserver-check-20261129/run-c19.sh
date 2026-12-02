#!/usr/bin/env bash
D=/srv/home/yuechunsun/tools/lean/build/newserver-check-20261129
cd $D/c19/pkg && timeout 14400 /srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh python3 proof/check.py --jobs 32 --run-dir $D/c19/run > $D/c19.log 2>&1; echo "c19 rc=$?" > $D/c19.rc
