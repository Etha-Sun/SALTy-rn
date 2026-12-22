import os, re, sys

B = '/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/'
PK = {'W02': 'w02-avx-probe/work/e3-22-v3', 'W04': 'w04-e3-s8rmax/work/pkg-v3', 'W06': 'w06-e2-x8lut/work/pkg-v3',
      'W07': 'w07-e2-qs8vprelu/work/pkg-v3', 'W08': 'w08-e2-f32ibilinear/work/pkg-v3', 'W09': 'w09-e2-f32velu/work',
      'W10': 'w10-e2-f32vsigmoid/work/f32-vsigmoid-v3', 'W12': 'w12-e3-vclamp/work/pkg-v3',
      'W14': 'w14-e3-f32rmax/work/pkg-v3', 'W15': 'w15-e3-vcopysign/work/relocate-test',
      'W16': 'w16-e3-qs8f32cvt/work/pkg-v3', 'W17': 'w17-e3-rminmax-family/work/pkg-v3',
      'W21': 'w21-e3-f32rmax-avx/work/pkg-v3', 'W22': 'w22-e3-f32qs8cvt/work/pkg-v3',
      'W24': 'w24-e3-vsqrt/work', 'W27': 'w27-e3-vcmul/work'}
SKIP = ('/runs/', '/scratch/', '/dev/', '/run/', '/out/', '/logs/', '/.build/', '/build/', '/probe/', '/tools-vendor/')

if __name__ == '__main__':
    for k, d in PK.items():
        for root, _, fs in os.walk(B + d):
            rel = root[len(B + d):] + '/'
            if any(x in rel for x in SKIP):
                continue
            for f in fs:
                p = os.path.join(root, f)
                if not f.endswith(('.h', '.in', '.v', '.c', '.py', '.json')):
                    continue
                try:
                    t = open(p, errors='replace').read()
                except Exception:
                    continue
                r = len(re.findall(r'__riscv_\w+', t))
                h = len(re.findall(r'HVX_Vector|Q6_\w+', t))
                if r + h > 0:
                    print(k, '|', p[len(B) + len(d):], '| rvv', r, 'hvx', h, os.path.getsize(p))
