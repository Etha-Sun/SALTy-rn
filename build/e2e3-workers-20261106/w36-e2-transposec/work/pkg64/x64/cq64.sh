#!/bin/bash
# usage: cq64.sh <file.v relative to x64/coq> ...   compile with the QCP flags; maps the x16 libraries (work/proof/coq) and XtLibG (x64/coq/XtLibG)
set -e
X=$(cd "$(dirname "$0")" && pwd)
W=$(cd "$X/.." && pwd)
R=/srv/home/yuechunsun/tools/lean
FLAGS=$(python3 -c "import json;print(' '.join(json.load(open('$R/.local/qcp/runtime/coq-flags.json'))['flags'][2:]))")
P=$W/proof/coq
for f in "$@"; do
  (cd $X/coq && timeout 1800 prlimit --as=34359738368 $R/.local/qcp/env-exec.sh coqc $FLAGS -R $P/XtLib XtLib -R $P/VektoSpec VektoSpec -R $P/VektoRvv VektoRvv -R $P/X86Lib X86Lib -R $P/CommonLib CommonLib -R XtLibG XtLibG "$f") && echo "OK $f"
done
