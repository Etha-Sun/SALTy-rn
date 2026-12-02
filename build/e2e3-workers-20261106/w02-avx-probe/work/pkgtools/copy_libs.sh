#!/usr/bin/env bash
# Development helper: copy the Coq libraries and generators used by the proofs into the package.
set -euo pipefail
W=/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w02-avx-probe/work
cd $W
P=f32-vabs-avx-v2
for f in AvxModel Bits AvxArray AvxWin AvxAuto; do cp probe/p9/proof/coq/$f.v $P/proof/coq/AvxShim/; done
for f in AvxLoop AvxWide avx_array_strategy_proof; do cp vabs-avx/proof/coq/AvxShim/$f.v $P/proof/coq/AvxShim/; done
cp probe/p9/gen_auto.py $P/proof/gen/gen_auto.py
cp probe/p10/chunks.py $P/proof/gen/chunks.py
cp tools-cfg/annotate.py $P/proof/gen/annotate.py
ls $P/proof/coq/AvxShim $P/proof/gen
grep -n "^Require\|^From" $P/proof/coq/AvxShim/*.v | grep -v "Coq\|SimpleC\|AUXLib\|Logic\.\|SetsClass" || true
diff -q vabs-avx/proof/coq/AvxShim/AvxModel.v probe/p9/proof/coq/AvxModel.v || true
