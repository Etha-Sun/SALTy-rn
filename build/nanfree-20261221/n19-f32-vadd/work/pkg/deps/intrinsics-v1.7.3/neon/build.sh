#!/bin/bash
# usage: build.sh <dir containing a copy of lib/neon/*.v> : compiles NeonLib.v and NeonLibFacts.v with the QCP coqc flags
set -e
D=$(cd "$(dirname "$0")" && pwd)
W=${1:-$D}
cd "$W"
Q=$D/../../tools/qcoqc.sh
for f in NeonLib NeonLibFacts; do
  if [ -f $f.v ]; then timeout 1800 bash $Q -Q . NeonLib $f.v; fi
done
