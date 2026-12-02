#!/usr/bin/env bash
# dev: compile the pinned library models and the per-lane theory from scratch (clean .vo first); prints Print Assumptions of the lane theorems.
W=${VEKTO_W:?}
L=/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/intrinsics-v1.7.0
C=$W/dev/coqc.sh
rm -f $W/dev/lib/x86/*.vo* $W/dev/lib/x86/*.glob $W/dev/lib/rvv/*.vo* $W/dev/lib/rvv/*.glob $W/coq/*.vo* $W/coq/*.glob
# the library files are copied byte-identically from the pinned library directory
for f in X86Base.v X86Range.v X86Lib.v; do cmp $L/x86/$f $W/dev/lib/x86/$f || exit 1; done
for f in RvvModel.v RvvNan.v RvvArray.v; do cmp $L/rvv/$f $W/dev/lib/rvv/$f || exit 1; done
cd $W/dev/lib/x86 || exit 1
for f in X86Base X86Range X86Lib; do timeout 1800 $C -Q . X86Lib $f.v || { echo "FAIL $f"; exit 1; }; done
cd $W/dev/lib/rvv || exit 1
for f in RvvModel RvvNan RvvArray; do timeout 3000 $C -Q . VektoRvv $f.v || { echo "FAIL $f"; exit 1; }; done
cd $W/coq || exit 1
for f in FloatComm FloatLane ClampRel ClampRel2 AddMulRel AddRel PreluLane LaneAll UCharFacts PreluSpec MagicConst VcFacts RvvChunk X86Chunk X86Prelu X86PreluC X86Tail; do
  timeout 3000 $C -Q $W/dev/lib/x86 X86Lib -Q $W/dev/lib/rvv VektoRvv -Q . PreluSpec $f.v > $W/logs/coq-$f.log 2>&1 || { echo "FAIL $f"; cat $W/logs/coq-$f.log | head -20; exit 1; }
  echo "ok $f"
done
grep -lwE "Admitted|Axiom|Parameter" *.v && echo "FORBIDDEN TEXT FOUND" || echo "no Admitted/Axiom/Parameter word in coq/*.v"
grep -c "Classical_Prop.classic" $W/logs/coq-LaneAll.log
