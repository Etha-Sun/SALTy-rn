#!/bin/bash
# usage: run_probe.sh  -> work/logs/xcC-hw-w10-nan.txt
D="$(cd "$(dirname "$0")" && pwd)"
W=$D/../../../..
. $W/tools/env.sh
mkdir -p $W/scratch/xcC
$RVVCC -Wno-uninitialized $D/xcC_probe.c -o $W/scratch/xcC/xcC_probe || exit 1
OUT=$W/logs/xcC-hw-w10-nan.txt
: > $OUT
for v in 128 256 512; do
  echo "== qemu-riscv64 7.2 VLEN $v" >> $OUT
  $Q72 -cpu rv64,v=true,vlen=$v,vext_spec=v1.0 $W/scratch/xcC/xcC_probe >> $OUT 2>&1
done
echo "== qemu-riscv64 11.1.3 VLEN 256" >> $OUT
$Q11 -cpu rv64,v=true,vlen=256,vext_spec=v1.0 $W/scratch/xcC/xcC_probe >> $OUT 2>&1
cat $OUT
