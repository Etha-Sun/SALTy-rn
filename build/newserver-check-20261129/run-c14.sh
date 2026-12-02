#!/usr/bin/env bash
D=/srv/home/yuechunsun/tools/lean/build/newserver-check-20261129
cd $D/c14/pkg && timeout 7200 /srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh python3 proof/check.py --jobs 32 --run-dir $D/c14/run > $D/c14.log 2>&1; echo "c14 rc=$?" > $D/c14.rc
