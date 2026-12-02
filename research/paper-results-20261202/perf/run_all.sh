#!/bin/bash
# Tier 1 for all 8 fixed E1 kernels: dynamic insn counts (QEMU 11, PC-range of test_rvv) at VLEN 128/256/512,
# Bopt original vs Bopt_fixed, same harness/inputs, zig cc -O2 -fno-inline (keeps test_rvv a separate function).
set -e
cd "$(dirname "$0")"
Z=/srv/home/yuechunsun/tools/lean/research/sol-pipeline-comparison-20261030/tools/ziglang/zig
Q=/srv/home/yuechunsun/tools/lean/research/sol-pipeline-comparison-20261030/tools/qemu-11.1.3-dl/x/usr/bin/qemu-riscv64
export ZIG_GLOBAL_CACHE_DIR=$PWD/.zigcache ZIG_LOCAL_CACHE_DIR=$PWD/.zigcache
mkdir -p bin logs
echo "kernel,shape,variant,vlen,total_insns,vector_insns,vset_insns,static_bytes,checksum" > results-all.csv
: > mix-all.txt
EW="N=37 N=1024 N=16384"
declare -A SH
SH[c05-maxpool]="P=1,K=5,C=11 P=4,K=9,C=70 P=8,K=25,C=260"
SH[c07-argmaxpool]="P=1,K=5,C=11 P=4,K=9,C=70 P=8,K=25,C=260"
SH[c08-qs8-vadd]=$EW; SH[c13-qu8-vadd]=$EW; SH[c15-qs8-vlrelu]=$EW; SH[c16-qs8-vcvt]=$EW; SH[c30-u8-vclamp]=$EW
SH[c17-x32-packw]="G=1,NC=5,KC=5,EB=3 G=1,NC=32,KC=48,EB=2 G=2,NC=129,KC=100,EB=1"
for d in c05-maxpool c07-argmaxpool c08-qs8-vadd c13-qu8-vadd c15-qs8-vlrelu c16-qs8-vcvt c17-x32-packw c30-u8-vclamp; do
 for sh in ${SH[$d]}; do
  defs=""; for kv in ${sh//,/ }; do defs="$defs -D$kv"; done
  for v in orig fixed; do
   bin=bin/$d.$v.${sh//[=,]/_}
   $Z cc -target riscv64-linux-musl -mcpu=baseline_rv64+v -O2 -fno-inline $defs -DKSRC="\"$v.c\"" -Isrc/$d -o $bin src/$d/main.c 2>logs/build.$d.$v.err
   read addr size < <(readelf -sW $bin | awk '$8=="test_rvv"{print $2, $3}')
   for vl in 128 256 512; do
    log=logs/tmp.log
    out=$($Q -cpu rv64,v=true,vlen=$vl,elen=64,vext_spec=v1.0 -one-insn-per-tb -d in_asm,exec,nochain -D $log $bin)
    r=$(python3 -I count_insns.py $log 0x$addr $((0x$addr+size)))
    set -- $r
    echo "$d,${sh//,/;},$v,$vl,$1,$2,$3,$size,${out##* }" >> results-all.csv
    echo "$d $sh $v vlen=$vl $4" >> mix-all.txt
    rm -f $log
   done
  done
 done
done
# c05: Bopt unchanged -> machine code of test_rvv must be identical
for f in bin/c05-maxpool.orig.*; do echo "$f $(python3 -I fnbytes.py $f) | $(python3 -I fnbytes.py ${f/.orig./.fixed.})"; done > c05-identity.txt
cat c05-identity.txt
