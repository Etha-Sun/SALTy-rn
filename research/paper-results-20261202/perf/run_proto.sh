#!/bin/bash
# Prototype: dynamic instruction counts (QEMU) + static size, orig vs fixed Bopt. Single-threaded, small memory.
set -e
cd "$(dirname "$0")"
Z=/srv/home/yuechunsun/tools/lean/research/sol-pipeline-comparison-20261030/tools/ziglang/zig
Q=/srv/home/yuechunsun/tools/lean/research/sol-pipeline-comparison-20261030/tools/qemu-11.1.3-dl/x/usr/bin/qemu-riscv64
export ZIG_GLOBAL_CACHE_DIR=$PWD/.zigcache ZIG_LOCAL_CACHE_DIR=$PWD/.zigcache
echo "kernel,variant,N,vlen,total_insns,vector_insns,vset_insns,static_bytes,checksum" > results.csv
: > mix.txt
for d in c13-qu8-vadd c30-u8-vclamp; do for N in 64 1024; do for v in orig fixed; do
  bin=bin/$d.$v.N$N
  $Z cc -target riscv64-linux-musl -mcpu=baseline_rv64+v -O2 -fno-inline -DN=$N -DKSRC="\"$v.c\"" -Isrc/$d -o $bin src/$d/main.c 2>/dev/null
  read addr size < <(readelf -sW $bin | awk '$8=="test_rvv"{print $2, $3}')
  for vl in 128 256 512; do
    log=logs/$d.$v.N$N.vlen$vl.log
    out=$($Q -cpu rv64,v=true,vlen=$vl,elen=64,vext_spec=v1.0 -one-insn-per-tb -d in_asm,exec,nochain -D $log $bin)
    r=$(python3 -I count_insns.py $log 0x$addr $((0x$addr+size)))
    set -- $r
    echo "$d,$v,$N,$vl,$1,$2,$3,$size,${out##* }" >> results.csv
    echo "$d $v N=$N vlen=$vl $4" >> mix.txt
    rm -f $log
  done
done; done; done
column -s, -t results.csv
