#!/usr/bin/env bash
# Development: build and compile Witness.v against dev1/b the same way proof/check.py does.
set -uo pipefail
W=/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w02-avx-probe/work
cd $W
python3 pkgtools/wit_dev.py
timeout 600 bash pkgtools/coqc2.sh dev1/b dev1/b/Probe/Witness.v 2>&1 | grep -v "^Warning\|previously bound\|overriding\|^/srv" | tail -${1:-40}
echo WIT-DONE
