#!/bin/bash
# usage: cqg.sh <dir-with-generated-files> <logic path> <file.v> [timeout]   compile a QCP-generated / proof file with the package -R mappings
set -e
X=$(cd "$(dirname "$0")" && pwd)
W=$(cd "$X/.." && pwd)
R=/srv/home/yuechunsun/tools/lean
FLAGS=$(python3 -c "import json;print(' '.join(json.load(open('$R/.local/qcp/runtime/coq-flags.json'))['flags'][2:]))")
D=$(cd "$1" && pwd)
cd "$D"
timeout ${4:-3600} prlimit --as=34359738368 $R/.local/qcp/env-exec.sh coqc $FLAGS -R $W/proof/coq/XtLib XtLib -R $W/proof/coq/VektoSpec VektoSpec -R $W/proof/coq/VektoRvv VektoRvv -R $W/proof/coq/X86Lib X86Lib -R $W/proof/coq/CommonLib CommonLib -R $X/coq/XtLibG XtLibG -R $X/coq/XtLibG8 XtLibG8 -R $X/coq/XtLibG24 XtLibG24 -R "$D" "$2" "$3" && echo "OK $3"
