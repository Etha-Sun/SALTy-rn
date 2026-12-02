#!/bin/bash
# usage: cq.sh <file.v> ...   compile Coq files in order with the QCP flags plus -R mappings of this work dir (single files; always with timeout)
set -e
W=$(cd "$(dirname "$0")/.." && pwd)
R=/srv/home/yuechunsun/tools/lean
FLAGS=$(python3 -c "import json;print(' '.join(json.load(open('$R/.local/qcp/runtime/coq-flags.json'))['flags'][2:]))")
for f in "$@"; do
  (cd $W/proof/coq && timeout 1800 prlimit --as=34359738368 $R/.local/qcp/env-exec.sh coqc $FLAGS -R XtLib XtLib -R VektoSpec VektoSpec -R VektoRvv VektoRvv -R X86Lib X86Lib -R CommonLib CommonLib "$f") && echo "OK $f"
done
