"""Cross-check that no RVV/HVX contract-bearing file was missed by tools/extract_contracts.py."""
import json, os, re

B = '/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/'
HERE = os.path.dirname(os.path.abspath(__file__))
PK = {'W02': 'w02-avx-probe/work/e3-22-v3', 'W04': 'w04-e3-s8rmax/work/pkg-v3', 'W06': 'w06-e2-x8lut/work/pkg-v3',
      'W07': 'w07-e2-qs8vprelu/work/pkg-v3', 'W08': 'w08-e2-f32ibilinear/work/pkg-v3', 'W09': 'w09-e2-f32velu/work',
      'W10': 'w10-e2-f32vsigmoid/work/f32-vsigmoid-v3', 'W12': 'w12-e3-vclamp/work/pkg-v3',
      'W14': 'w14-e3-f32rmax/work/pkg-v3', 'W15': 'w15-e3-vcopysign/work/relocate-test',
      'W16': 'w16-e3-qs8f32cvt/work/pkg-v3', 'W17': 'w17-e3-rminmax-family/work/pkg-v3',
      'W21': 'w21-e3-f32rmax-avx/work/pkg-v3', 'W22': 'w22-e3-f32qs8cvt/work/pkg-v3',
      'W24': 'w24-e3-vsqrt/work', 'W27': 'w27-e3-vcmul/work'}
SKIP = ('/runs/', '/scratch/', '/dev/', '/run/', '/out/', '/logs/', '/.build/', '/build/', '/probe/', '/tools-vendor/',
        '/run-final', '/tool/', '/tools/', '/target-gen/')
raw = json.load(open(os.path.join(HERE, '..', 'logs', 'contracts_raw.json')))
names = {r['name'] for r in raw}
pat = re.compile(r'\b(qcp_p_\w+|__riscv_\w+|Q6_\w+)\s*\([^;{}]*\)\s*/\*@', re.S)
seen = set()
for k, d in PK.items():
    for root, _, fs in os.walk(B + d):
        rel = root[len(B + d):] + '/'
        if any(x in rel for x in SKIP):
            continue
        for f in fs:
            if not f.endswith(('.h', '.in', '.c', '.v')):
                continue
            p = os.path.join(root, f)
            t = open(p, errors='replace').read()
            hits = {m.group(1) for m in pat.finditer(t)}
            if hits:
                line = '%s %s %d %s' % (k, p[len(B + d):], len(hits),
                                        'in-inventory' if hits <= names else 'NOT-IN-INVENTORY: %s' % sorted(hits - names)[:6])
                if line not in seen:
                    seen.add(line)
                    print(line)
