#!/usr/bin/env bash
# Development: compile the package manual proof file against dev1/b (goal compiled there under logic path Probe).
set -uo pipefail
W=/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w02-avx-probe/work
cd $W
B=$W/dev1/b
sed 's/From VabsUnit/From Probe/' f32-vabs-avx-v2/proof/coq/Unit/vabs_manual.v > $B/Probe/vabs_manual.v
bash pkgtools/coqc2.sh $B $B/Probe/vabs_manual.v 2>&1 | grep -v "^Warning\|previously bound\|overriding\|^/srv" | tail -30
echo MANUAL-DONE
