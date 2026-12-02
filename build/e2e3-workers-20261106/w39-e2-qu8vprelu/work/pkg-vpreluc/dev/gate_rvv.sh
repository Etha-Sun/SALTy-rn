#!/usr/bin/env bash
# dev: prove all VCs of an RVV unit (parallel Part files), assemble Checked.v against VC_Correct, check assumptions.
# usage: gate_rvv.sh <kernel> <vlen> [nparts=32]
K=$1
V=$2
NP=${3:-32}
W=${VEKTO_W:?}
ENV=/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh
D=$W/dev/ru/$K-$V
NS=PreluRvv$V
PD=$D/parts
rm -rf $PD; mkdir -p $PD
QQ="-Q $W/dev/lib/x86 X86Lib -Q $W/dev/lib/rvv VektoRvv -Q $W/coq PreluSpec -Q $D/s $NS -Q $D/o $NS -Q $D/vs VektoSpec -Q $PD ${NS}Parts"
HAND=$W/proof-src/$K/rvv_hand.v
[ -f $HAND ] || HAND=-
python3 -I $W/dev/gen_parts_rvv.py $K $V $D/o/flat_goal.v $W/proof-src/rvv_header.v.in $HAND $PD $NP || exit 1
S0=$(date +%s)
cd $D
for i in $(seq 0 $((NP-1))); do
  F=$(printf "Part%02d" $i)
  ( timeout 3000 $ENV prlimit --as=34359738368 python3 -I $W/dev/coqc_wrap.py $QQ $PD/$F.v > $PD/$F.log 2>&1; echo "$F rc=$?" >> $PD/summary.txt ) &
done
wait
grep -c "rc=0" $PD/summary.txt
grep -v "rc=0" $PD/summary.txt
timeout 3000 $ENV prlimit --as=34359738368 python3 -I $W/dev/coqc_wrap.py $QQ $PD/Checked.v > $PD/Checked.log 2>&1; echo "Checked rc=$?"
cat $PD/Part*.log > $PD/all.log
python3 -I $W/dev/axcheck.py $PD/all.log
echo "VCs: $(wc -l < $PD/names.txt) seconds=$(( $(date +%s) - S0 ))"
grep -n "Error" $PD/Part*.log | head -5
echo GATE-END
