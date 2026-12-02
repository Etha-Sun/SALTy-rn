#!/bin/bash
# usage: cqp24.sh <file.v relative to x8/coq> ...   compile with the QCP flags; maps the x16 libraries (work/proof/coq) and XtLibG8 (x8/coq/XtLibG8)
set -e
X=$(cd "$(dirname "$0")" && pwd)
W=$(cd "$X/.." && pwd)
R=/srv/home/yuechunsun/tools/lean
FLAGS=$(python3 -c "import json;print(' '.join(json.load(open('$R/.local/qcp/runtime/coq-flags.json'))['flags'][2:]))")
BLD=$W
P=$BLD/proof/coq
for f in "$@"; do
  (cd $X/coq && timeout 1800 prlimit --as=34359738368 $R/.local/qcp/env-exec.sh coqc $FLAGS -R $P/XtLib XtLib -R $P/VektoSpec VektoSpec -R $P/VektoRvv VektoRvv -R $P/X86Lib X86Lib -R $P/CommonLib CommonLib -R XtLibG XtLibG -R XtLibG8 XtLibG8 -R XtLibG24 XtLibG24 "$f") && echo "OK $f"
done
