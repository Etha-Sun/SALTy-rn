#!/usr/bin/env bash
set -e; R=/srv/home/yuechunsun/tools/lean/build/newserver-check-20261129/gemm3; test ! -e $R; mkdir -p $R; cp -a /srv/home/yuechunsun/tools/lean/build/e1-codex-20261111/c03-gemm-igemm/work/pkg-gemm $R/pkg; test -f $R/pkg/proof/check_gemm_msg47.py
cd $R/pkg; set +e; timeout 28800 /srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh python3 proof/check_gemm_msg47.py --jobs 32 --run-dir $R/run --execute > /srv/home/yuechunsun/tools/lean/build/newserver-check-20261129/gemm3.log 2>&1; echo "gemm3 rc=$?" > /srv/home/yuechunsun/tools/lean/build/newserver-check-20261129/gemm3.rc
