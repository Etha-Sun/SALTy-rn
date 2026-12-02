#!/bin/bash
# usage: cqx.sh <dir> <logic path of dir> <file.v> [timeout]   compile a QCP-generated / proof file of the x86 units (strategy dir mapped as XtP)
W=$(cd "$(dirname "$0")/.." && pwd)
R=/srv/home/yuechunsun/tools/lean
FLAGS=$(python3 -c "import json;print(' '.join(json.load(open('$R/.local/qcp/runtime/coq-flags.json'))['flags'][2:]))")
D=$(cd "$1" && pwd)
STRAT=${STRATDIR:-$W/dev/x16sse2/strat_out}
cd "$D" || exit 1
timeout ${4:-3600} prlimit --as=34359738368 $R/.local/qcp/env-exec.sh coqc $FLAGS -R $W/proof/coq/XtLib XtLib -R $W/proof/coq/VektoSpec VektoSpec -R $W/proof/coq/VektoRvv VektoRvv -R $W/proof/coq/X86Lib X86Lib -R $W/proof/coq/CommonLib CommonLib -R $STRAT XtP -R "$D" "$2" "$3" && echo "OK $3"
