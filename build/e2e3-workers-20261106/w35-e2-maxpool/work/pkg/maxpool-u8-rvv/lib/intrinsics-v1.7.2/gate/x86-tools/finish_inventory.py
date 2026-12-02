"""Merge probe results, coverage scan, classification and the hand-written package profiles into inventory.json."""
import json, re, os, sys, collections
inv = json.load(open('inventory.json'))

PROFILE = {
 'W02': dict(kernel='f32-vlrelu avx-u16 (E3-22)', register='u32 lanes, UIntArray (X-C out-parameter)', memory='loads: exact-N array (loadu_si256: base+offset); stores: exact-N undef block, no remainder',
             nan_policy='mul: deterministic SDM first-operand rule (exact); sqrt exact', difftest_compare='bit-exact', difftest_cases='38207 (ledger difftest/avx/total_cases)'),
 'W06': dict(kernel='x8-lut avx2-u128', register='u64 lanes, UInt64Array (4 per __m256i, 2 per __m128i); memory = UCharArray bytes', memory='loads: exact 16/32-byte UCharArray at the pointer; stores: undef block m>=N with remainder',
             nan_policy='n/a (integer only)', difftest_compare='bit-exact', difftest_cases='385503 in the v2 record per PROOF-GUIDE (re-run by check.py; stored results removed)'),
 'W07': dict(kernel='qs8-vprelu avx2-u16', register='u32 lanes, UIntArray (lane = signed-wrapped int)', memory='byte memory via CharArray, exact-N arrays with Zlength fixed; loads at the pointer',
             nan_policy='add/mul: fp32_add/fp32_mul of FloatLib => NaN lane = 0x7F800001; min/max exact (x86_min/x86_max from PreluSpec.PreluCore)', difftest_compare='exact except NaN-equal for add/mul', difftest_cases='see ledger (difftest/x86/run.py)'),
 'W08': dict(kernel='f32-ibilinear sse-u8', register='u32 lanes, UIntArray (__m128 only)', memory='base+offset via (size_t)p - b with InFloatArray/OutFloatArray predicates',
             nan_policy='add/sub/mul: fp32_* of FloatLib => 0x7F800001', difftest_compare='bit-exact except NaN model lane matches any NaN', difftest_cases='see proof/lib/sse_difftest.py'),
 'W09': dict(kernel='f32-velu avx2-rr1-lut4-p4-perm-u32', register='u32 lanes, UIntArray', memory='loads: exact-N / base+offset (loadu_si256); stores: undef block m>=N with remainder',
             nan_policy='sub/mul/fmadd/fmsub: every NaN result = 0xFFC00000 (documented abstraction); max exact', difftest_compare='exact except NaN-equal for sub/mul/fmadd/fmsub', difftest_cases='x86/difftest/run500 (500 cases per op) + 2288577-byte dt.v'),
 'W10': dict(kernel='f32-vsigmoid avx-rr2-p5-div-u16', register='u32 lanes, UIntArray', memory='loads: exact-N (loadu_si256: base+offset); stores: undef block m>=N with remainder',
             nan_policy='add/sub/mul/div: fp32_* of FloatLib => 0x7F800001; cmp/or/andnot/blendv exact', difftest_compare='arithmetic: bits equal or both NaN; others exact', difftest_cases='28 ok_<op> lemmas by vm_compute (DiffData.v) + list-level DiffListCheck'),
 'W12': dict(kernel='u8/s8-vclamp avx2-u128', register='u32 lanes, UIntArray; memory = Char/UCharArray bytes (two instantiations s8/u8)', memory='loads: base + byte offset in a byte array; stores: undef byte block m>=N with remainder; sizeof axiom Hsz (user-approved 11-09)',
             nan_policy='n/a (integer only)', difftest_compare='bit-exact', difftest_cases='contracts/difftest/avx/hw.c'),
 'W15': dict(kernel='f32-vcopysign avx-u16', register='u32 lanes, UIntArray', memory='loads exact-N (loadu_si256: base+offset); stores exact-N undef block',
             nan_policy='bitwise ops exact', difftest_compare='bit-exact', difftest_cases='proof/difftest/run_avx.py'),
 'W16': dict(kernel='qs8-f32-vcvt avx2-u16', register='u32 lanes, UIntArray', memory='loadl_epi64: base + byte offset in CharArray; stores: undef block m>=N with remainder',
             nan_policy='mul: RELATION fp32_mul_ok (product, or any NaN if the product is a NaN) via exists-R contract', difftest_compare='NaN-class for mul', difftest_cases='6000 per op class (x86_dt.c)'),
 'W21': dict(kernel='f32-rmax avx-u32-acc4', register='u32 lanes, UIntArray', memory='loadu_ps: base+index (idx*sizeof(float)) form',
             nan_policy='max exact (second-operand rule, signed zero)', difftest_compare='bit-exact', difftest_cases='proof/difftest/x86_dt.c with pool.h specials'),
 'W24': dict(kernel='f32-vsqrt avx-sqrt / avx-rsqrt', register='u32 lanes, UIntArray', memory='loads exact-N; stores exact-N undef block',
             nan_policy='sqrt exact SDM rule (NaN quieted, negative -> 0xFFC00000)', difftest_compare='bit-exact', difftest_cases='29207 avx cases (ledger)'),
 'W27': dict(kernel='f32-vcmul fma3-u16', register='u32 lanes, UIntArray', memory='loads: base+offset (loadu_ps, loadu_si256); stores exact-N undef block',
             nan_policy='mul/add/sub/fmadd/fnmadd: fp32_*/Bfma with FloatLib NaN => 0x7F800001; sqrt exact', difftest_compare='bit-exact or both NaN (lane_eq_nan)', difftest_cases='>= 19800 per arithmetic op (ledger)'),
}
for pk, p in PROFILE.items():
    inv['packages'][pk]['profile'] = p
inv['hardware_probe'] = dict(
    float_grid='36 special binary32 values (+-0, +-Inf, qNaN/sNaN with and without payload, denormals, min normal, max finite, +-1, +-2, ...), '
                'every pair (every triple for FMA); hw = gcc 11.4 / clang 20.1.2 (-O0/-O2) on this host, MXCSR default; see hw/hw_f32.c, tools/probe_gen.py, tools/probe_cmp.py',
    float_results=json.load(open('logs/probe_cmp_gcc_O2.json')),
    int_probe='42 integer/shuffle/shift/pack list functions x 160 vectors (x immediates) against gcc -mavx2; tools/intprobe.py; 179 package-function combinations, 0 bad cases',
    int_results=json.load(open('logs/intprobe_summary.json')))
inv['difftest_coverage_scan'] = json.load(open('logs/coverage_scan.json'))
inv['classification'] = dict(rows=json.load(open('logs/classify.json')),
                             note='heuristic (tools/classify.py): names in >= 2 packages, identical / naming-only / detail / shape')
inv['in_development_packages_extra_names'] = json.load(open('logs/dev_names.json'))
inv['scope_notes'] = dict(
    not_intrinsics=['qcp_assert (front-end form of assert)', 'unaligned_store_u16 / unaligned_store_u32 (W12: ordinary XNNPACK helpers with C bodies, contracted by le_bytes_*; per COMMON-RULES gate 6 they need body-execution difftest or a proved body)',
                    'xnn_reduce_max_f32 chain (W21: avx_reduce_list is a composite of intrinsics, not an intrinsic)'],
    qcp_copy='qcp_copy___m128/___m256/___m128i/___m256i are rule-tool (R31) copy helpers, not CPU instructions; same shape in all packages except the u64 variant of W06')
json.dump(inv, open('inventory.json', 'w'), indent=1, ensure_ascii=False)
print('ok', len(json.dumps(inv)))
