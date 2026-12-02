import json, sys
sys.path.insert(0, '/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w30-intr-x86/work/tools')
from common import *


def walk(o, path=''):
    if isinstance(o, dict):
        for k, v in o.items():
            yield from walk(v, path + '/' + k)
    elif isinstance(o, list):
        for i, v in enumerate(o):
            yield from walk(v, path + '[%d]' % i)
    else:
        yield path, o


for k, (root, files, _) in PKGS.items():
    L = json.load(open(B + root + '/ledger.json'))
    print('=====', k)
    for p, v in walk(L):
        pl = p.lower()
        if 'difftest' in pl or 'intrinsic' in pl or 'faithful' in pl or 'nan' in pl:
            print(' ', p, ':', str(v)[:400])
