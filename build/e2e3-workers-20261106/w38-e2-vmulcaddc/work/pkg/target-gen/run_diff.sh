#!/bin/bash
# usage: run_diff.sh <rvv-kernel.c> <source-sse.c> <outdir>
# Builds the x86 SSE source, the scalar c4 reference (x86 and RISC-V, no contraction) and the RVV target;
# runs the RVV binaries under QEMU 7.2 and 11.1.3 at VLEN 128/256/512 (also with rvv_ta_all_1s/ma_all_1s)
# for both modes (valid: min/max not NaN; nanbounds: min or max NaN), and compares.
set -u
. "$(dirname "$0")/env.sh"
H=$(cd "$(dirname "$0")" && pwd)
K=$1; SSE=$2; OUT=$3
mkdir -p $OUT/bin $OUT/res
SC=$X/src/f32-vmulcaddc/gen/f32-vmulcaddc-c4-minmax-scalar-2x.c
INC="-I$X -I$X/include -I$TOOLS/stub-include"
KN=$(grep -o 'xnn_f32_vmulcaddc_minmax_ukernel_c4__rvv[a-z0-9_]*' $K | head -1)
echo "rvv kernel symbol: $KN"
gcc -O2 -msse2 -mno-fma -ffp-contract=off $INC -DKERNEL=xnn_f32_vmulcaddc_minmax_ukernel_c4__sse_2x $SSE $H/driver.c -lm -o $OUT/bin/x86_sse || exit 10
gcc -O2 -mno-fma -ffp-contract=off $INC -DKERNEL=xnn_f32_vmulcaddc_minmax_ukernel_c4__scalar_2x $SC $H/driver.c -lm -o $OUT/bin/x86_scalar || exit 11
RVCC="$ZIG cc -target riscv64-linux-musl -mcpu=baseline_rv64+v -O2 -ffp-contract=off -static $INC"
$RVCC -DKERNEL=$KN $K $H/driver.c -o $OUT/bin/rvv || exit 12
$RVCC -DKERNEL=xnn_f32_vmulcaddc_minmax_ukernel_c4__scalar_2x $SC $H/driver.c -o $OUT/bin/rv_scalar || exit 13
fail=0
for mode in valid nanbounds; do
  $OUT/bin/x86_sse $OUT/res/$mode.x86_sse.out $mode || { echo RUNFAIL x86_sse; fail=1; }
  $OUT/bin/x86_scalar $OUT/res/$mode.x86_scalar.out $mode || { echo RUNFAIL x86_scalar; fail=1; }
  $QRV -cpu rv64,v=true,vlen=128,vext_spec=v1.0 $OUT/bin/rv_scalar $OUT/res/$mode.rv_scalar.out $mode || { echo RUNFAIL rv_scalar; fail=1; }
  for vl in 128 256 512; do
    for cfg in plain ta1s; do
      EXTRA=""; [ $cfg = ta1s ] && EXTRA=",rvv_ta_all_1s=true,rvv_ma_all_1s=true"
      $QRV -cpu rv64,v=true,vlen=$vl,vext_spec=v1.0$EXTRA $OUT/bin/rvv $OUT/res/$mode.rvv$vl.$cfg.out $mode || { echo RUNFAIL rvv$vl $cfg; fail=1; }
      $QRV11 -cpu rv64,v=true,vlen=$vl,vext_spec=v1.0$EXTRA $OUT/bin/rvv $OUT/res/$mode.rvv$vl.$cfg.q11.out $mode || { echo RUNFAIL rvv$vl $cfg q11; fail=1; }
    done
  done
done
echo "== comparisons (valid mode: all must be numerically equal) =="
for vl in 128 256 512; do
  for cfg in plain ta1s; do
    for q in "" ".q11"; do
      R=$OUT/res/valid.rvv$vl.$cfg$q.out
      echo -n "valid rvv$vl $cfg$q vs x86_sse: "; python3 $H/compare.py $R $OUT/res/valid.x86_sse.out | tail -1
      echo -n "valid rvv$vl $cfg$q vs rv_scalar: "; python3 $H/compare.py $R $OUT/res/valid.rv_scalar.out | tail -1
    done
  done
done
echo -n "valid x86_scalar vs x86_sse: "; python3 $H/compare.py $OUT/res/valid.x86_scalar.out $OUT/res/valid.x86_sse.out | tail -1
echo -n "valid rv_scalar vs x86_scalar: "; python3 $H/compare.py $OUT/res/valid.rv_scalar.out $OUT/res/valid.x86_scalar.out | tail -1
echo "== NaN bounds (expected: numerical differences, original A != B) =="
echo -n "nanbounds rvv128 vs x86_sse: "; python3 $H/compare.py $OUT/res/nanbounds.rvv128.plain.out $OUT/res/nanbounds.x86_sse.out | tail -1
echo -n "nanbounds rv_scalar vs x86_sse: "; python3 $H/compare.py $OUT/res/nanbounds.rv_scalar.out $OUT/res/nanbounds.x86_sse.out | tail -1
echo "runfail=$fail"
exit $fail
