#!/bin/bash
# usage: run_diff.sh <rvv-kernel.c> <outdir>
# Builds: x86 AVX source, x86 scalar rr2_p5_div_u1 and config-fallback scalar lut64_p2_div_u2, and the RVV target;
# runs the RVV target in qemu at VLEN 128/256/512 (7.2 and 11.1.3) and compares bit-exactly.
set -u
. "$(dirname "$0")/env.sh"
H=$W/target-gen
K=$1; OUT=$2
mkdir -p $OUT/in $OUT/bin $OUT/res
python3 $H/gen_inputs.py $OUT/in > $OUT/gen.log
SRC=$X/src/f32-vsigmoid/gen
INC="-I$X -I$X/include -I/srv/home/yuechunsun/tools/lean/tools/rvv_ptr_lower/stub-include"
build_x86() { # name file kernel flags
  gcc -O2 -ffp-contract=off $4 $INC -DKERNEL=$3 $2 $H/driver.c -lm -o $OUT/bin/$1 || return 1
}
build_x86 avx_src       $W/f32-vsigmoid-v2/impl/f32-vsigmoid-avx-rr2-p5-div-u16.c xnn_f32_vsigmoid_ukernel__avx_rr2_p5_div_u16 "-mavx" || exit 10
build_x86 scalar_p5_u1  $SRC/f32-vsigmoid-scalar-rr2-p5-div-u1.c xnn_f32_vsigmoid_ukernel__scalar_rr2_p5_div_u1 "-mno-fma" || exit 11
build_x86 scalar_p5_u4  $SRC/f32-vsigmoid-scalar-rr2-p5-div-u4.c xnn_f32_vsigmoid_ukernel__scalar_rr2_p5_div_u4 "-mno-fma" || exit 11
build_x86 scalar_fallback "$SRC/f32-vsigmoid-scalar-rr2-lut64-p2-div-u2.c $X/src/tables/exp2minus-k-over-64.c" xnn_f32_vsigmoid_ukernel__scalar_rr2_lut64_p2_div_u2 "-mno-fma" || exit 11
KN=$(grep -o 'xnn_f32_vsigmoid_ukernel__rvv[a-z0-9_]*' $K | head -1)
echo "rvv kernel symbol: $KN"
$ZIG cc -target riscv64-linux-musl -mcpu=baseline_rv64+v -O2 -ffp-contract=off -static $INC -DKERNEL=$KN $K $H/driver.c -o $OUT/bin/rvv || exit 12
$ZIG cc -target riscv64-linux-musl -mcpu=baseline_rv64+v -O2 -ffp-contract=off -static $INC -DKERNEL=$KN $K $H/driver.c -S -o $OUT/bin/rvv.s 2>/dev/null
fail=0
for set in $(ls $OUT/in | sed 's/\.bin$//'); do
  I=$OUT/in/$set.bin
  for v in avx_src scalar_p5_u1 scalar_p5_u4 scalar_fallback; do
    $OUT/bin/$v $I $OUT/res/$set.$v.out 2> $OUT/res/$set.$v.err || { echo "RUNFAIL $v $set"; fail=1; }
  done
  for vl in 128 256 512; do
    $QRV -cpu rv64,v=true,vlen=$vl,vext_spec=v1.0 $OUT/bin/rvv $I $OUT/res/$set.rvv$vl.out 2> $OUT/res/$set.rvv$vl.err || { echo "RUNFAIL rvv$vl $set"; fail=1; }
    $QRV11 -cpu rv64,v=true,vlen=$vl,vext_spec=v1.0 $OUT/bin/rvv $I $OUT/res/$set.rvv${vl}q11.out 2> $OUT/res/$set.rvv${vl}q11.err || { echo "RUNFAIL rvv${vl}q11 $set"; fail=1; }
  done
done
echo "== comparisons =="
for set in $(ls $OUT/in | sed 's/\.bin$//'); do
  R=$OUT/res/$set
  for vl in 128 256 512; do
    echo -n "$set rvv$vl vs avx_src: "; python3 $H/compare.py $R.rvv$vl.out $R.avx_src.out | head -3 | tr '\n' ' '; echo
    echo -n "$set rvv$vl(q11) vs avx_src: "; python3 $H/compare.py $R.rvv${vl}q11.out $R.avx_src.out | head -3 | tr '\n' ' '; echo
    echo -n "$set rvv$vl vs scalar_p5_u1: "; python3 $H/compare.py $R.rvv$vl.out $R.scalar_p5_u1.out | head -3 | tr '\n' ' '; echo
  done
  echo -n "$set avx_src vs scalar_p5_u1: "; python3 $H/compare.py $R.avx_src.out $R.scalar_p5_u1.out | head -3 | tr '\n' ' '; echo
  echo -n "$set avx_src vs scalar_p5_u4: "; python3 $H/compare.py $R.avx_src.out $R.scalar_p5_u4.out | head -3 | tr '\n' ' '; echo
  echo -n "$set avx_src vs scalar_fallback: "; python3 $H/compare.py $R.avx_src.out $R.scalar_fallback.out | head -3 | tr '\n' ' '; echo
done
exit $fail
