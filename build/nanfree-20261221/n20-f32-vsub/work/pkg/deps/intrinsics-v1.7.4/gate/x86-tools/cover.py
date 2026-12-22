"""Phase-1 difftest coverage scan of the approved x86 packages: which special-value classes appear as literals in the
harness sources (C and pool generators), the harness/summary files, and the case counts recorded in ledgers."""
import sys, re, json, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *

HARN = {
 'W02': ['contracts/x86/difftest/avx_dt.c', 'contracts/x86/difftest/gen_pool.py', 'contracts/x86/difftest/gen_coq.py'],
 'W06': ['contracts/difftest/avx/hw.c', 'contracts/difftest/avx/Defs.v', 'contracts/difftest/avx/Driver.v'],
 'W07': ['difftest/x86/hw_list.c', 'difftest/x86/run.py'],
 'W08': ['proof/difftest/sse_dt.c'],
 'W09': ['x86/difftest/x86_dt.c', 'x86/difftest/run_difftest_x86.py'],
 'W10': ['difftest/avx_ops.c', 'difftest/avx_lists.c', 'difftest/gen_pool.py', 'difftest/consts.c'],
 'W12': ['contracts/difftest/avx/hw.c'],
 'W15': ['proof/difftest/hw_avx.c', 'proof/difftest/run_avx.py'],
 'W16': ['proof/difftest/x86_dt.c'],
 'W21': ['proof/difftest/x86_dt.c', 'proof/difftest/pool.h'],
 'W24': ['contracts/x86/difftest/avx_dt.c', 'contracts/x86/difftest/gen_pool.py'],
 'W27': ['contracts/x86/difftest/avx_dt.c', 'contracts/x86/difftest/gen_pool.py'],
}


def classes(text):
    lits = set(int(x, 16) for x in re.findall(r'\b0[xX]([0-9a-fA-F]{8})(?![0-9a-fA-F])', text))
    c = {}
    f = lambda pred: any(pred(v) for v in lits)
    expo = lambda v: (v >> 23) & 255
    man = lambda v: v & 0x7FFFFF
    c['sNaN'] = f(lambda v: expo(v) == 255 and man(v) != 0 and not (v & 0x400000))
    c['qNaN'] = f(lambda v: expo(v) == 255 and (v & 0x400000))
    c['NaN_payload'] = f(lambda v: expo(v) == 255 and (man(v) & 0x3FFFFF) != 0)
    c['negNaN'] = f(lambda v: expo(v) == 255 and man(v) != 0 and (v >> 31))
    c['Inf'] = f(lambda v: expo(v) == 255 and man(v) == 0 and not (v >> 31))
    c['-Inf'] = f(lambda v: expo(v) == 255 and man(v) == 0 and (v >> 31))
    c['+0'] = 0 in lits
    c['-0'] = 0x80000000 in lits
    c['denormal'] = f(lambda v: expo(v) == 0 and man(v) != 0)
    c['maxfinite'] = f(lambda v: (v & 0x7FFFFFFF) == 0x7F7FFFFF)
    c['int_bounds'] = f(lambda v: v in (0x7FFFFFFF, 0x80000000, 0xFFFFFFFF))
    c['random'] = bool(re.search(r'rnd|rand|xorshift|splitmix|random|rs \^=', text))
    return [k for k, v in c.items() if v]


out = {}
for pk, files in HARN.items():
    root = PKGS[pk][0]
    ent = {}
    for f in files:
        p = B + root + '/' + f
        if os.path.exists(p):
            t = read(p)
            ent[f] = dict(sha256=sha(open(p, 'rb').read()), classes=classes(t), bytes=len(t))
        else:
            ent[f] = 'MISSING'
    out[pk] = ent
    print(pk)
    for f, e in ent.items():
        print('   ', f, e if isinstance(e, str) else e['classes'])
json.dump(out, open('logs/coverage_scan.json', 'w'), indent=1)
