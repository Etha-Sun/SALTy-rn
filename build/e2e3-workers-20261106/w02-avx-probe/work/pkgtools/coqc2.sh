#!/usr/bin/env bash
# Development helper: usage coqc2.sh <dir> file.v...  (mappings: <dir> AvxShim, <dir>/Probe Probe, <dir>/Spec VektoSpec, <dir>/Bridge VabsBridge)
set -euo pipefail
dir="$1"; shift
flags=$(python3 -c "import json,os;print(' '.join(json.load(open(os.environ['QCP_COQ_FLAGS']))['flags'][2:]))")
for f in "$@"; do
  qcp-env coqc $flags -Q "$dir" AvxShim -Q "$dir/Probe" Probe -Q "$dir/Spec" VektoSpec -Q "$dir/Bridge" VabsBridge "$f"
done
