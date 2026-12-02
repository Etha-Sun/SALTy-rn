#!/usr/bin/env bash
set -uo pipefail
W=/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w02-avx-probe/work
P=$W/f32-vabs-avx-v2
T=$W/dev1/t
rm -rf $T; mkdir -p $T/V
cp $P/spec/observation.v $T/V/Observation.v
cp $P/proof/bridge/Refl.v $T/V/Refl.v
flags=$(python3 -c "import json,os;print(' '.join(json.load(open(os.environ['QCP_COQ_FLAGS']))['flags'][2:]))")
cd $T
qcp-env coqc $flags -Q V VektoSpec V/Observation.v 2>&1 | grep -v "^Warning\|previously\|overriding"
qcp-env coqc $flags -Q V VektoSpec V/Refl.v 2>&1 | grep -v "^Warning\|previously\|overriding"
echo REFL-DONE
