#!/bin/bash
# usage: xct.sh <xc run dir> <file.v> <timeout> : compile one file of a cross-check run dir (logical names from BUILD.json) and time it
W=/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w32-intr-rvv-hvx/work
cd "$1"
flags=$(python3 -I -c "
import json
b=json.load(open('BUILD.json'))
print(' '.join('-Q %s %s' % (d, n) for d, n in b['logical']))")
start=$(date +%s)
timeout "$3" python3 -I $W/tools/coqc.py $flags -Q $W/lib/rvv VektoRvv "$2"
echo "rc=$? seconds=$(( $(date +%s) - start ))"
