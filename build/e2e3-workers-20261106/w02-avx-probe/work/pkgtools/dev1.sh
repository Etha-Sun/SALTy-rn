#!/usr/bin/env bash
# Development: run the package pipeline up to QCP into dev1/ (mirrors what proof/check.py will do).
set -euo pipefail
W=/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w02-avx-probe/work
cd $W
P=$W/f32-vabs-avx-v2
D=$W/dev1
rm -rf $D; mkdir -p $D/gen
cp vabs-avx/proof/annotations/gen_vabs_patches.py $P/proof/annotations/gen_patches.py
python3 $P/proof/annotations/gen_patches.py u8 u16 u24 > $P/proof/annotations/patches.json
gcc -E -P -CC -nostdinc -I $P/shim/include -I $P/impl $P/spec.c -o $D/spec_exp.c
bash tool16/run.sh $D/spec_exp.c --out-dir $D/tool --isa x86 --preprocessed 2>&1 | tail -3
python3 tools-cfg/annotate.py $D/tool/spec_exp.normalized.c $P/proof/annotations/patches.json $D/vabs_unit.c
bash tools-cfg/qcp_run.sh $D/vabs_unit.c $D/o -slp $P/proof/c/AvxShim AvxShim 2>&1 | tail -20
ls $D/o
