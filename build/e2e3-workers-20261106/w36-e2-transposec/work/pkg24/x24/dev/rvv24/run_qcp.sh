#!/bin/bash
# usage: run_qcp.sh <vlen> [timeout]
set -e
cd "$(dirname "$0")"
v=$1
python3 gen_unit.py $v ${OUTU:-u$v.c}
gcc -E -P -CC -nostdinc u$v.c -o u${v}_exp.c
mkdir -p gen$v
timeout ${2:-900} /srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh qcp --arch=64 --endian=little --no-float-finite-vc --no-exec-info --input-file=u${v}_exp.c --coq-output-dir=gen$v --coq-logic-path=XtRvv24_$v > qcp$v.log 2>&1 && echo "qcp ok" || echo "qcp rc=$?"
grep -v "^Start to parse\|^File Path\|^Finish parsing" qcp$v.log | head -${3:-40} | cut -c1-260
