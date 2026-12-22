"""Find every file in the 16 approved packages that carries an x86 intrinsic contract (read-only scan)."""
import os, re, sys, json
B = '/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/'
PK = {
 'W02': 'w02-avx-probe/work/e3-22-v3',
 'W04': 'w04-e3-s8rmax/work/pkg-v3',
 'W06': 'w06-e2-x8lut/work/pkg-v3',
 'W07': 'w07-e2-qs8vprelu/work/pkg-v3',
 'W08': 'w08-e2-f32ibilinear/work/pkg-v3',
 'W09': 'w09-e2-f32velu/work',
 'W10': 'w10-e2-f32vsigmoid/work/f32-vsigmoid-v3',
 'W12': 'w12-e3-vclamp/work/pkg-v3',
 'W14': 'w14-e3-f32rmax/work/pkg-v3',
 'W15': 'w15-e3-vcopysign/work/relocate-test',
 'W16': 'w16-e3-qs8f32cvt/work/pkg-v3',
 'W17': 'w17-e3-rminmax-family/work/pkg-v3',
 'W21': 'w21-e3-f32rmax-avx/work/pkg-v3',
 'W22': 'w22-e3-f32qs8cvt/work/pkg-v3',
 'W24': 'w24-e3-vsqrt/work',
 'W27': 'w27-e3-vcmul/work',
}
SKIP = ('runs', 'scratch', 'dev', 'run', 'out', 'logs', '.build', 'build', '__pycache__', 'probe', 'tools-vendor',
        'run-final7', 'impl', 'lowered', 'units', 'gen')
pat = re.compile(r'\bqcpo?_*_?mm|qcp_copy___m')
res = {}
for k, d in PK.items():
    hits = []
    for root, ds, fs in os.walk(B + d):
        ds[:] = [x for x in ds if x not in SKIP]
        rel = os.path.relpath(root, B + d)
        for f in fs:
            if not f.endswith(('.h', '.h.in', '.hpp')):
                continue
            p = os.path.join(root, f)
            t = open(p, errors='replace').read()
            n = len(re.findall(r'(?m)^\s*(?:void|__m\w+|float|int|unsigned\s+\w+|\w+)\s+\**\s*(qcpo?__mm\w+|qcp_copy___m\w+|_mm\w+)\s*\([^;{}]*\)\s*/\*@', t))
            if n:
                hits.append((os.path.join(rel, f), n))
    res[k] = hits
    print(k, d)
    for h in hits:
        print('   ', h)
