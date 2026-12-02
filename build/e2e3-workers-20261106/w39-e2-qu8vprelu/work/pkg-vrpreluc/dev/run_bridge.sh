#!/usr/bin/env bash
# dev: QCP on the bridge unit of one kernel.  usage: run_bridge.sh <vprelu|vpreluc|vrpreluc>
K=$1
V=${2:-256}
N=$((V/8))
NOGEN=${3:-}
W=${VEKTO_W:?}
ENV=/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh
D=$W/dev/brrun/$K-$V
rm -rf $D; mkdir -p $D/b $D/s $D/vs
[ -n "$NOGEN" ] || python3 -I $W/dev/gen_spec.py $K $W/dev/br/$K
python3 -I - $W/dev/br/$K $D/unit.c $N <<'PY'
import sys
d, out, N = sys.argv[1:4]
spec = open(d + "/spec.c").read().replace("@N@", N); br = open(d + "/bridge.c").read().replace("@N@", N); cm = open(d + "/compare.c").read()
i = spec.index("\nint equivalent(")
head, tail = spec[:i], spec[i:]
k = head.index("typedef unsigned long long size_t;")
front = ('/*@ Import Coq Require Import PreluSpec.UCharFacts */\n'
         '/*@ Extern Coq (uint8_list : list Z -> Prop) */\n'
         '/*@ include strategies "ubr.strategies" */\n')
drop = lambda t: "\n".join(l for l in t.split("\n") if not l.startswith("/*@ Import"))
open(out, "w").write(head[:k] + front + head[k:] + "\n" + drop(br) + "\n" + cm + "\n" + tail)
PY
gcc -E -P -CC -nostdinc $D/unit.c -o $D/b/flat.c || exit 1
QD=$(dirname $(realpath $($ENV which qcp)))
FL=$QCP_COQ_FLAGS
cd $D
# observation relation
cp $W/spec/observation.v $D/vs/
timeout 600 $ENV python3 -I $W/dev/coqc_wrap.py -Q $D/vs VektoSpec $D/vs/observation.v || exit 1
# strategies
timeout 600 $ENV $QD/StrategyCheck --arch=64 --endian=little --no-exec-info --input-file=$W/proof-src/c/bridge/ubr.strategies --coq-output-dir=$D/s --coq-logic-path=UBrStrat > $D/strat.log 2>&1
echo "strategycheck rc=$?"
cp $W/proof-src/ubr_strategy_proof.v $D/s/
QQ="-Q $W/dev/lib/x86 X86Lib -Q $W/dev/lib/rvv VektoRvv -Q $W/coq PreluSpec -Q $D/vs VektoSpec -Q $D/s UBrStrat -Q $D/b PreluBridge"
for f in ubr_strategy_goal.v ubr_strategy_proof.v; do
  timeout 1200 $ENV python3 -I $W/dev/coqc_wrap.py $QQ $D/s/$f > $D/strat.$f.log 2>&1; echo "coqc $f rc=$?"
done
timeout 1800 $ENV qcp --arch=64 --endian=little --no-float-finite-vc --no-exec-info --input-file=$D/b/flat.c --coq-output-dir=$D/b --coq-logic-path=PreluBridge -slp $W/proof-src/c/bridge UBrStrat > $D/qcp.log 2>&1
echo "qcp rc=$?"
tail -5 $D/qcp.log
ls $D/b
# --- Coq side
timeout 3000 $ENV python3 -I $W/dev/coqc_wrap.py $QQ $D/b/flat_goal.v > $D/goal.log 2>&1; echo "coqc flat_goal rc=$?"
python3 -I $W/dev/gen_bridge_body.py $D/b/flat_goal.v $W/proof-src/$K/header.v $W/proof-src/$K/${HAND:-hand.v} $D/b/Checked.v
timeout 3000 $ENV python3 -I $W/dev/coqc_wrap.py $QQ $D/b/Checked.v > $D/checked.log 2>&1; echo "coqc Checked rc=$?"
grep -n "Error" -B2 -A12 $D/checked.log | head -60
