#!/usr/bin/env bash
# Development helper: copy the rewrite tool (repo 1.6.0 + proposed R24) into the package.
set -euo pipefail
W=/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w02-avx-probe/work
cd $W
P=f32-vabs-avx-v2
rm -rf $P/tool
mkdir -p $P/tool/provenance
cp -r tool16/rvv_ptr_lower $P/tool/rvv_ptr_lower
rm -rf $P/tool/rvv_ptr_lower/__pycache__
cp tool16/r24_rule.py tool16/replace_r24.py tool16/patch_r24_on16.py tool16/mk.sh $P/tool/provenance/
grep -n "TOOL_VERSION =" $P/tool/rvv_ptr_lower/rvv_ptr_lower.py | head -3
ls $P/tool/rvv_ptr_lower
git -C /srv/home/yuechunsun/tools/lean log -1 --format=%h -- tools/rvv_ptr_lower
