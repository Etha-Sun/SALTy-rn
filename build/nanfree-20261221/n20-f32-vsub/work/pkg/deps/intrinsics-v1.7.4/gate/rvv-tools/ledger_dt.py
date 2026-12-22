import json, sys

B = '/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/'
P = {'W04': 'w04-e3-s8rmax/work/pkg-v3', 'W06': 'w06-e2-x8lut/work/pkg-v3', 'W07': 'w07-e2-qs8vprelu/work/pkg-v3',
     'W08': 'w08-e2-f32ibilinear/work/pkg-v3', 'W09': 'w09-e2-f32velu/work',
     'W10': 'w10-e2-f32vsigmoid/work/f32-vsigmoid-v3', 'W14': 'w14-e3-f32rmax/work/pkg-v3',
     'W15': 'w15-e3-vcopysign/work/relocate-test', 'W17': 'w17-e3-rminmax-family/work/pkg-v3',
     'W22': 'w22-e3-f32qs8cvt/work/pkg-v3'}


def walk(o, path=''):
    if isinstance(o, dict):
        for k, v in o.items():
            walk(v, path + '/' + k)
    elif isinstance(o, list):
        for i, v in enumerate(o):
            walk(v, path + '[%d]' % i)
    else:
        s = str(o)
        if 'difftest' in path.lower() or 'difftest' in s.lower() or 'differential' in s.lower():
            print(path, '=', s[:700])


for k, p in P.items():
    try:
        j = json.load(open(B + p + '/ledger.json'))
    except Exception as e:
        print(k, 'ERR', e)
        continue
    print('=====', k, list(j.keys()))
    walk(j)
