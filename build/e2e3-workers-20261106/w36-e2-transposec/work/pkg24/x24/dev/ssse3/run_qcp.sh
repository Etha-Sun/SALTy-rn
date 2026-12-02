#!/bin/bash
# usage: run_qcp.sh <name> [timeout] [lines]   (unit <name>.c in this directory; output gen_<name>/; strategies from strat/)
cd "$(dirname "$0")" || exit 1
n=$1
gcc -E -P -CC -nostdinc $n.c -o ${n}_exp.c || exit 1
mkdir -p gen_$n slp
cp strat/xt_def.h strat/xt_x86.strategies slp/
timeout ${2:-900} /srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh qcp --arch=64 --endian=little --no-float-finite-vc --no-exec-info --input-file=${n}_exp.c --coq-output-dir=gen_$n --coq-logic-path=XtX24u_$n -slp $PWD/slp XtP > qcp_$n.log 2>&1 && echo "qcp ok" || echo "qcp rc=$?"
grep -v "^Start to parse\|^File Path\|^Finish parsing" qcp_$n.log | head -${3:-40} | cut -c1-300
