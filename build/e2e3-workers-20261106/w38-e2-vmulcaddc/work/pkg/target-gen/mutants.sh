#!/bin/bash
# usage: mutants.sh <rvv-kernel.c> <outdir>
# Negative controls: each mutant of the frozen RVV target must be detected by the differential suite
# (compare against the unmutated RISC-V scalar reference output, bit level, valid mode).
set -u
. "$(dirname "$0")/env.sh"
H=$(cd "$(dirname "$0")" && pwd)
K=$1; OUT=$2
mkdir -p $OUT
INC="-I$X -I$X/include -I$TOOLS/stub-include"
RVCC="$ZIG cc -target riscv64-linux-musl -mcpu=baseline_rv64+v -O2 -ffp-contract=off -static $INC"
KN=xnn_f32_vmulcaddc_minmax_ukernel_c4__rvv_2x
SC=$X/src/f32-vmulcaddc/gen/f32-vmulcaddc-c4-minmax-scalar-2x.c
$RVCC -DKERNEL=xnn_f32_vmulcaddc_minmax_ukernel_c4__scalar_2x $SC $H/driver.c -o $OUT/rv_scalar || exit 1
$QRV -cpu rv64,v=true,vlen=128,vext_spec=v1.0 $OUT/rv_scalar $OUT/ref.out valid || exit 1
total=0; detected=0
mut() { # name, python substitution expression applied to source text
  name=$1
  python3 - "$K" "$OUT/$name.c" "$2" <<'PY'
import sys
src = open(sys.argv[1]).read()
dst = sys.argv[2]
mode = sys.argv[3]
if mode == 'fma':
    # fuse multiply and add: vfmadd(vacc, vscale, vbias)
    for r in ('0', '1'):
        a = '      vacc%sx0123 = __riscv_vfmul_vv_f32m1(vacc%sx0123, vscale0123, vl);\n' % (r, r)
        assert a in src
        src = src.replace(a, '')
        b = '      vacc%sx0123 = __riscv_vfadd_vv_f32m1(vacc%sx0123, vbias0123, vl);\n' % (r, r)
        assert b in src
        src = src.replace(b, '      vacc%sx0123 = __riscv_vfmadd_vv_f32m1(vacc%sx0123, vscale0123, vbias0123, vl);\n' % (r, r))
elif mode == 'minmax_swap':
    src = src.replace('__riscv_vfmax_vf_f32m1', '@@MAX@@').replace('__riscv_vfmin_vf_f32m1', '__riscv_vfmax_vf_f32m1').replace('@@MAX@@', '__riscv_vfmin_vf_f32m1')
elif mode == 'tail_vl4':
    assert 'const size_t vl = __riscv_vsetvl_e32m1(c >> 2);' in src
    src = src.replace('const size_t vl = __riscv_vsetvl_e32m1(c >> 2);', 'const size_t vl = __riscv_vsetvl_e32m1(4);')
elif mode == 'no_alias':
    a = '    if XNN_UNPREDICTABLE(rows < 2) {\n      i1 = i0;\n      o1 = o0;\n    }\n'
    assert a in src
    src = src.replace(a, '')
elif mode == 'bias_offset':
    src = src.replace('__riscv_vle32_v_f32m1(w + 4, vl)', '__riscv_vle32_v_f32m1(w + 3, vl)')
elif mode == 'scale_bias_swap':
    src = src.replace('vle32_v_f32m1(w, vl)', 'vle32_v_f32m1(w + 4, vl)', 1)
elif mode == 'tail_one_less':
    a = '      __riscv_vse32_v_f32m1(o1, vacc1x0123, vl);\n      o1 = (float*) ((uintptr_t) o1 + c);'
    assert a in src
    src = src.replace(a, '      __riscv_vse32_v_f32m1(o1, vacc1x0123, vl > 1 ? vl - 1 : vl);\n      o1 = (float*) ((uintptr_t) o1 + c);')
elif mode == 'min_only_max_dropped':
    a = '      vacc0x0123 = __riscv_vfmax_vf_f32m1(vacc0x0123, vmin, vl);\n      vacc1x0123 = __riscv_vfmax_vf_f32m1(vacc1x0123, vmin, vl);\n'
    assert a in src
    src = src.replace(a, '', 1)
else:
    raise SystemExit('unknown mutant')
open(dst, 'w').write(src)
PY
  $RVCC -DKERNEL=$KN $OUT/$name.c $H/driver.c -o $OUT/$name.bin || { echo "BUILDFAIL $name"; return; }
  $QRV -cpu rv64,v=true,vlen=128,vext_spec=v1.0 $OUT/$name.bin $OUT/$name.out valid
  python3 $H/compare.py $OUT/$name.out $OUT/ref.out > $OUT/$name.cmp 2>&1; rc=$?
  total=$((total+1))
  # detection = any bit-level difference from the scalar reference (bit_different>0 or numerically different)
  if grep -q 'bit_different=0 ' $OUT/$name.cmp && [ $rc -eq 0 ]; then echo "MUTANT-SURVIVED $name"; else detected=$((detected+1)); echo "detected $name: $(tail -1 $OUT/$name.cmp)"; fi
}
mut fma fma
mut minmax_swap minmax_swap
mut tail_vl4 tail_vl4
mut bias_offset bias_offset
mut scale_bias_swap scale_bias_swap
mut tail_one_less tail_one_less
mut max_dropped min_only_max_dropped
echo "mutants=$total detected=$detected"
[ $total -eq $detected ]
