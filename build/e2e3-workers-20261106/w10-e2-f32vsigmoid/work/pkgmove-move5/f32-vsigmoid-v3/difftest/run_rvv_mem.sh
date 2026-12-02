#!/bin/bash
# builds rvv_mem.c and runs it at VLEN 128/256/512 on qemu 7.2 (-> rvv_mem<V>.out) and 11.1.3 (-> rvv_mem<V>q11.out)
set -u
. /srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w10-e2-f32vsigmoid/work/target-gen/env.sh
D=$W/f32-vsigmoid-v3/difftest
cd $D
$ZIG cc -target riscv64-linux-musl -mcpu=baseline_rv64+v -O2 -ffp-contract=off -static rvv_mem.c -o rvv_mem || exit 1
for vl in 128 256 512; do
  $QRV -cpu rv64,v=true,vlen=$vl,vext_spec=v1.0 ./rvv_mem > rvv_mem$vl.out || echo "RUNFAIL 7.2 $vl"
  $QRV11 -cpu rv64,v=true,vlen=$vl,vext_spec=v1.0 ./rvv_mem > rvv_mem${vl}q11.out || echo "RUNFAIL 11 $vl"
done
wc -l rvv_mem*.out
md5sum rvv_mem*.out
rm -f rvv_mem
