#!/usr/bin/env bash
# dev: QCP on the RVV unit of one kernel and one VLEN.  usage: run_rvv.sh <kernel> <vlen> [stage: qcp|coq]
K=$1
V=$2
STAGE=${3:-qcp}
W=${VEKTO_W:?}
ENV=/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh
D=$W/dev/ru/$K-$V
NS=PreluRvv$V
SRC=$W/proof-src/c/rvv
if [ "$STAGE" = qcp ]; then
rm -rf $D; mkdir -p $D/o $D/s
python3 -I $W/dev/gen_rvv_unit.py $K $V $W/dev/lowered/$K/rvv/qu8-$K-rvv-u1v.lowered.c $W/dev/br/$K/bridge.c $D || exit 1
cp $D/unit.c $D/unit0.c
python3 -I - $D/unit0.c $D/unit1.c <<'PY'
import sys
t = open(sys.argv[1]).read()
open(sys.argv[2], "w").write(t)
PY
gcc -E -P -CC -nostdinc $D/unit1.c -o $D/o/flat.c || exit 1
QD=$(dirname $(realpath $($ENV which qcp)))
cd $D
timeout 600 $ENV $QD/StrategyCheck --arch=64 --endian=little --no-exec-info --input-file=$SRC/rvv.strategies --coq-output-dir=$D/s --coq-logic-path=$NS > $D/strat.log 2>&1
echo "strategycheck rvv rc=$?"
timeout 600 $ENV $QD/StrategyCheck --arch=64 --endian=little --no-exec-info --input-file=$SRC/mod1.strategies --coq-output-dir=$D/s --coq-logic-path=$NS > $D/strat1.log 2>&1
echo "strategycheck mod1 rc=$?"
S0=$(date +%s)
timeout 1800 $ENV qcp --arch=64 --endian=little --no-float-finite-vc --no-exec-info --input-file=$D/o/flat.c --coq-output-dir=$D/o --coq-logic-path=$NS -slp $SRC $NS > $D/qcp.log 2>&1
echo "qcp rc=$? seconds=$(( $(date +%s) - S0 ))"
tail -6 $D/qcp.log | cut -c1-300
ls $D/o
fi
if [ "$STAGE" = coq ] || [ "$STAGE" = all ]; then
mkdir -p $D/vs; cp $W/spec/observation.v $D/vs/
QQ="-Q $W/dev/lib/x86 X86Lib -Q $W/dev/lib/rvv VektoRvv -Q $W/coq PreluSpec -Q $D/s $NS -Q $D/o $NS -Q $D/vs VektoSpec"
sed "s/@V@/$V/g" $W/proof-src/rvv_strategy_proof.v.in > $D/s/rvv_strategy_proof.v
cp $D/Model.v $D/s/Model.v
sed "s/PreluRvv/$NS/g" $W/proof-src/mod1_strategy_proof.v > $D/s/mod1_strategy_proof.v
cd $D
for f in Model.v mod1_strategy_goal.v mod1_strategy_proof.v rvv_strategy_goal.v rvv_strategy_proof.v; do
  timeout 1200 $ENV python3 -I $W/dev/coqc_wrap.py $QQ $D/s/$f > $D/coq.$f.log 2>&1; echo "coqc $f rc=$?"
done
timeout 3000 $ENV python3 -I $W/dev/coqc_wrap.py $QQ $D/o/flat_goal.v > $D/coq.flat_goal.log 2>&1; echo "coqc flat_goal rc=$?"
fi
