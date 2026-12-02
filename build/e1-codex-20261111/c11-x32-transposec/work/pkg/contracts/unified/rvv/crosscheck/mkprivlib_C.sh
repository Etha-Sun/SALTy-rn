#!/bin/bash
# private compiled copy of the library (RvvModel, RvvNan) under scratch/xcC/lib; usage: mkprivlib_C.sh
set -e
W=/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w32-intr-rvv-hvx/work
D=$W/scratch/xcC/lib
mkdir -p $D
cp $W/lib/rvv/RvvModel.v $W/lib/rvv/RvvNan.v $D/
cd $D
for f in RvvModel RvvNan; do
  timeout 3600 python3 -I $W/tools/coqc.py -Q . VektoRvv $f.v
done
echo lib ok
