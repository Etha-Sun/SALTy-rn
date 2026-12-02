#!/usr/bin/env bash
# dev: QCP on the AVX2 unit of one kernel.  usage: run_avx.sh <kernel> [qcp|coq]
K=$1
STAGE=${2:-qcp}
W=${VEKTO_W:?}
ENV=/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh
D=$W/dev/au/$K
NS=PreluAvx
SRC=$W/proof-src/c/avx
if [ "$STAGE" = qcp ]; then
rm -rf $D; mkdir -p $D/o $D/s
python3 -I $W/dev/gen_avx_unit.py $K $W/dev/lowered/$K/x86/qu8-$K-avx2-u16.normalized.c $W/dev/br/$K/bridge.c $D || exit 1
python3 -I - $D <<'PY'
import sys
d = sys.argv[1]
t = open(d + "/unit.c").read()
t = t.replace("#define VEKTO_UNUSED 0", "#define VEKTO_X86_BYTES_UCHAR\n/*@ Import Coq Require Import PreluAvx.Model */", 1)
# the macro must precede the header: put it first
t = "#define VEKTO_X86_BYTES_UCHAR\n" + t.replace("#define VEKTO_X86_BYTES_UCHAR\n/*@ Import Coq Require Import PreluAvx.Model */", "/*@ Import Coq Require Import PreluAvx.Model */")
open(d + "/unit1.c", "w").write(t)
model = ("From Coq Require Import ZArith String List.\nFrom SimpleC.SL Require Export Mem SeparationLogic.\n"
         "Import Snaive_C_Rules64.\nLocal Open Scope string_scope.\nLocal Open Scope sac.\n")
for ty, n in (("__m256", 8), ("__m256i", 8), ("__m128i", 4)):
    model += 'Definition UndefStructPred%s (p : Z) : Assertion := UIntArray.undef_full &(p # "%s" ->ₛ "s") %d.\n' % (ty, ty, n)
open(d + "/Model.v", "w").write(model)
PY
gcc -E -P -CC -nostdinc $D/unit1.c -o $D/o/flat.c || exit 1
QD=$(dirname $(realpath $($ENV which qcp)))
cd $D
timeout 600 $ENV $QD/StrategyCheck --arch=64 --endian=little --no-exec-info --input-file=$SRC/avx.strategies --coq-output-dir=$D/s --coq-logic-path=$NS > $D/strat.log 2>&1
echo "strategycheck avx rc=$?"
timeout 600 $ENV $QD/StrategyCheck --arch=64 --endian=little --no-exec-info --input-file=$SRC/mod1.strategies --coq-output-dir=$D/s --coq-logic-path=$NS > $D/strat1.log 2>&1
echo "strategycheck mod1 rc=$?"
S0=$(date +%s)
timeout 7200 $ENV prlimit --as=103079215104 qcp --arch=64 --endian=little --no-float-finite-vc --no-exec-info --input-file=$D/o/flat.c --coq-output-dir=$D/o --coq-logic-path=$NS -slp $SRC $NS > $D/qcp.log 2>&1
echo "qcp rc=$? seconds=$(( $(date +%s) - S0 ))"
tail -6 $D/qcp.log | cut -c1-300
ls $D/o
fi
if [ "$STAGE" = coq ] || [ "$STAGE" = all ]; then
QQ="-Q $W/dev/lib/x86 X86Lib -Q $W/dev/lib/rvv VektoRvv -Q $W/coq PreluSpec -Q $D/s $NS -Q $D/o $NS"
sed "s/PreluRvv/$NS/g" $W/proof-src/mod1_strategy_proof.v > $D/s/mod1_strategy_proof.v
cp $W/proof-src/avx_strategy_proof.v.in $D/s/avx_strategy_proof.v
cp $D/Model.v $D/s/Model.v
cd $D
for f in Model.v mod1_strategy_goal.v mod1_strategy_proof.v avx_strategy_goal.v avx_strategy_proof.v; do
  timeout 1200 $ENV python3 -I $W/dev/coqc_wrap.py $QQ $D/s/$f > $D/coq.$f.log 2>&1; echo "coqc $f rc=$?"
done
timeout 7200 $ENV prlimit --as=34359738368 python3 -I $W/dev/coqc_wrap.py $QQ $D/o/flat_goal.v > $D/coq.flat_goal.log 2>&1; echo "coqc flat_goal rc=$?"
fi
